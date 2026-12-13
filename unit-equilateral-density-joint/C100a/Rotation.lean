module

public import C100a.Torus
public import C100a.Angle

@[expose] public section

namespace C100a
noncomputable section
open MeasureTheory UnitAddTorus Real
open scoped ComplexConjugate

def unit (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

theorem unit_parts (t : ℝ) : (unit t).re = cos t ∧ (unit t).im = sin t := by
  simp [unit,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]

@[simp] theorem unit_norm (t : ℝ) : ‖unit t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
@[simp] theorem unit_zero : unit 0 = 1 := by simp [unit]
theorem unit_arg {z : ℂ} (hz : ‖z‖ = 1) : unit z.arg = z := by
  simpa [hz,unit] using Complex.norm_mul_exp_arg_mul_I z

theorem unit_add (t s : ℝ) : unit (t+s) = unit t * unit s := by
  simp [unit,add_mul,Complex.exp_add]

@[simp] theorem unit_period (t : ℝ) : unit (t+2*π) = unit t := by
  apply Complex.ext <;> simp only [(unit_parts _).1,(unit_parts _).2,cos_add_two_pi,sin_add_two_pi]

@[fun_prop] theorem continuous_unit : Continuous unit := by unfold unit; fun_prop

def vector (n : Mode) : ℂ := ⟨n 0, n 1⟩
def freq (L : ℝ) (n : Mode) := 2*π/L * ‖vector n‖

theorem phase (n : Mode) (L : ℝ) (z : ℂ) :
    (mFourier n (wrap L z)).re =
      cos (2*π/L * ((n 0:ℝ)*z.re+(n 1:ℝ)*z.im)) := by
  simp only [mFourier,ContinuousMap.coe_mk,Fin.prod_univ_two,wrap,Matrix.cons_val_zero,
    Matrix.cons_val_one,fourier_coe_apply,Complex.ofReal_one,div_one,← Complex.exp_add]
  rw [← Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast
  ring

theorem char_circle (n : Mode) (L r t : ℝ) :
    (mFourier n (wrap L (unit t * r))).re =
      Angular.f (r * freq L n) (t + -(vector n).arg) := by
  rw [phase, Angular.f, ← sub_eq_add_neg, Real.cos_sub, freq]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,zero_add,(unit_parts _).1,(unit_parts _).2]
  congr 1
  have hc : ‖vector n‖ * cos (vector n).arg = n 0 := Complex.norm_mul_cos_arg _
  have hs : ‖vector n‖ * sin (vector n).arg = n 1 := Complex.norm_mul_sin_arg _
  rw [← hc,← hs]
  ring

namespace Pattern
variable (p : Pattern)

def pairs (L : ℝ) (sc : Nat) (q : Key) :=
  ∫ t, p.corr (wrap L (unit t * radius sc q)) ∂angles

theorem radial_series (L : ℝ) (sc : Nat) (q : Key) :
    HasSum (fun n => p.mass n * bessel.J (radius sc q * freq L n)) (p.pairs L sc q) := by
  let r := radius sc q
  let a (n : Mode) := r * freq L n
  let U (n : Mode) (t : ℝ) := p.mass n * Angular.f (a n) (t + -(vector n).arg)
  have hu (n : Mode) (t : ℝ) : ‖U n t‖ ≤ p.mass n := by
    unfold U
    rw [norm_mul,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ p.mass n from sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (Angular.bf _ _)
  have hi (n : Mode) : Integrable (U n) angles := by
    have hc : Continuous (U n) := by unfold U Angular.f; fun_prop
    exact Integrable.of_bound hc.aestronglyMeasurable _ (ae_of_all _ (hu n))
  have hp (n : Mode) : (∫ t, U n t ∂angles) = p.mass n * bessel.J (a n) := by
    have per : Function.Periodic (Angular.f (a n)) (2*π) := by
      intro t; simp [Angular.f]
    unfold U
    rw [integral_const_mul,mean_shift _ per]
    rfl
  have hc (t : ℝ) : p.corr (wrap L (unit t * r)) = ∑' n, U n t := by
    symm
    apply HasSum.tsum_eq
    exact (p.corr_series _).congr_fun fun n => by rw [char_circle]
  have hs : Summable fun n => ∫ t, ‖U n t‖ ∂angles := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _) ?_
      p.energy.summable
    intro n
    simpa using integral_mono (hi n).norm (integrable_const (p.mass n)) (hu n)
  have he := hasSum_integral_of_summable_integral_norm hi hs
  simp_rw [hp,← hc] at he
  exact he

def spectrum {L : ℝ} (hL : 0 < L) (sc : Nat) :
    Spectrum Mode sc p.density (p.pairs L sc) bessel.J where
  mass := p.mass
  freq := freq L
  pos _ := sq_nonneg _
  nonneg n := by unfold freq; positivity
  atom := p.atom
  dc := by rw [freq,show vector 0 = 0 from by apply Complex.ext <;> simp [vector], norm_zero,mul_zero]
  energy := p.energy
  pairs := p.radial_series L sc

end Pattern
end
end C100a
