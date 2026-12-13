module

public import C100a.Energy
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

namespace C100a
noncomputable section
open Real MeasureTheory Set Filter

def angles : Measure ℝ := (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Ioc 0 (2 * π))

instance : IsProbabilityMeasure angles where
  measure_univ := by
    simp only [angles,smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
      Real.volume_Ioc,sub_zero]
    exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top

theorem mean_turn (f : ℝ → ℝ) :
    (∫ t, f t ∂angles) = (2 * π)⁻¹ * ∫ t in (0:ℝ)..2*π, f t := by
  rw [angles, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
    intervalIntegral.integral_of_le (by positivity), smul_eq_mul]

theorem mean_shift (f : ℝ → ℝ) (hp : Function.Periodic f (2 * π)) (a : ℝ) :
    (∫ t, f (t+a) ∂angles) = ∫ t, f t ∂angles := by
  rw [mean_turn,mean_turn,intervalIntegral.integral_comp_add_right,zero_add,add_comm (2*π),
    hp.intervalIntegral_add_eq a 0,zero_add]

namespace Angular

def f (x t : ℝ) := cos (x * cos t)
def g (x t : ℝ) := -sin (x * cos t) * cos t
def h (x t : ℝ) := -cos (x * cos t) * cos t ^ 2

theorem bf (x t : ℝ) : ‖f x t‖ ≤ 1 := abs_cos_le_one _
theorem bg (x t : ℝ) : ‖g x t‖ ≤ 1 := by
  rw [g,Real.norm_eq_abs,abs_mul,abs_neg]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (abs_sin_le_one _)
theorem bh (x t : ℝ) : ‖h x t‖ ≤ 1 := by
  rw [h,Real.norm_eq_abs,abs_mul,abs_neg,abs_pow]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _))).trans (abs_cos_le_one _)

theorem int1 {u : ℝ → ℝ} (hc : Continuous u) (hb : ∀ t, ‖u t‖ ≤ 1) :
    Integrable u angles := Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ hb)

theorem avg_bound {u : ℝ → ℝ} (hb : ∀ t, ‖u t‖ ≤ 1) :
    |∫ t, u t ∂angles| ≤ 1 := by
  simpa using norm_integral_le_of_norm_le_const (μ:=angles) (f:=u) (ae_of_all _ hb)

def avg (u : ℝ → ℝ → ℝ) (x : ℝ) := ∫ t, u x t ∂angles

theorem diff_avg {u v : ℝ → ℝ → ℝ} (cu : ∀ x, Continuous (u x)) (cv : ∀ x, Continuous (v x))
    (bu : ∀ x t, ‖u x t‖ ≤ 1) (bv : ∀ x t, ‖v x t‖ ≤ 1)
    (hd : ∀ x t, HasDerivAt (fun y => u y t) (v x t) x) (x : ℝ) :
    HasDerivAt (avg u) (avg v x) x :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=u) (F':=v) (bound:=fun _ => 1)
    univ_mem (Eventually.of_forall fun y => (cu y).aestronglyMeasurable)
    (int1 (cu x) (bu x)) (cv x).aestronglyMeasurable
    (ae_of_all _ fun t y _ => bv y t) (integrable_const _)
    (ae_of_all _ fun t y _ => hd y t)).2

theorem cf (x : ℝ) : Continuous (f x) := by unfold f; fun_prop
theorem cg (x : ℝ) : Continuous (g x) := by unfold g; fun_prop
theorem ch (x : ℝ) : Continuous (h x) := by unfold h; fun_prop

theorem ode (x : ℝ) (hx : 0 < x) : avg h x + avg f x + avg g x / x = 0 := by
  let u (t : ℝ) := sin (x * cos t) * sin t
  let v (t : ℝ) := -(x * (h x t + f x t) + g x t)
  have diff (t : ℝ) : HasDerivAt u (v t) t := by
    have he := ((hasDerivAt_cos t).const_mul x).sin.mul (hasDerivAt_sin t)
    convert he using 1
    unfold v f g h
    linear_combination x * cos (x * cos t) * Real.sin_sq_add_cos_sq t
  have hv : Continuous v := by unfold v h f g; fun_prop
  have hi : (∫ t, v t ∂angles) = 0 := by
    rw [mean_turn,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => diff t) (hv.intervalIntegrable _ _)]
    simp [u]
  have ih := int1 (ch x) (bh x)
  have iF := int1 (cf x) (bf x)
  have ig := int1 (cg x) (bg x)
  unfold v at hi
  rw [integral_neg,integral_add (show Integrable (fun t => x * (h x t + f x t)) angles from (ih.add iF).const_mul x) ig,
    integral_const_mul,integral_add ih iF] at hi
  unfold avg
  field_simp
  linarith

end Angular
open Angular

def bessel : Wave where
  J := avg f
  D := avg g
  DD := avg h
  hj := diff_avg cf cg bf bg (by
    intro x t
    simpa [f,g] using ((hasDerivAt_id' x).mul_const (cos t)).cos)
  hd := diff_avg cg ch bg bh (by
    intro x t
    convert (((hasDerivAt_id' x).mul_const (cos t)).sin.neg.mul_const (cos t)) using 1
    · rfl
    · unfold h; ring)
  ode := ode
  atZero := by simp [avg,f]
  flat := by simp [avg,g]
  slope x := avg_bound (bg x)
  curve x := avg_bound (bh x)

end
end C100a
