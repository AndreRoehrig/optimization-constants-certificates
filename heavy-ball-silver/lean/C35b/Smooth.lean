import Mathlib.Analysis.Calculus.Deriv.Pow
import C35b.Gluing
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Deriv

/- Exact interpolation criterion for the classical smooth convex objective class. -/
namespace C35b
open Set Filter HeavyBallPEP.RecursiveGluing
open scoped RealInnerProductSpace Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {g : E → E}

structure Smooth (f : E → ℝ) (g : E → E) : Prop where
  convex : ConvexOn ℝ univ f
  gradient : ∀ x, HasGradientAt f (g x) x
  lip : ∀ x y, ‖g x - g y‖ ≤ ‖x - y‖

theorem Smooth.stationary (h : Smooth f g) (m : E) (hm : ∀ y, f m ≤ f y) : g m = 0 := by
  have hmin : IsLocalMin f m := Filter.Eventually.of_forall hm
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [map_zero]
  exact hmin.hasFDerivAt_eq_zero (h.gradient m).hasFDerivAt

theorem Smooth.line (h : Smooth f g) (x d : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • d)) ⟪g (x + t • d), d⟫ t := by
  have h' : HasDerivAt (fun s : ℝ => x + s • d) d t := by
    simpa using (((hasDerivAt_id' t).smul_const d).const_add x)
  exact (h.gradient _).hasFDerivAt.comp_hasDerivAt t h'

theorem Smooth.support (h : Smooth f g) (x y : E) : ⟪g x, y-x⟫ ≤ f y - f x := by
  let d := y-x
  have hc : ConvexOn ℝ univ (fun t : ℝ => f (x + t • d)) := by
    refine ⟨convex_univ, ?_⟩
    intro a _ b _ u v hu hv huv
    have hx : u • x + v • x = x := by rw [← add_smul, huv, one_smul]
    have eq : u • (x + a • d) + v • (x + b • d) =
        x + (u • a + v • b) • d := by
      rw [smul_add, smul_add, add_add_add_comm, hx, add_smul, smul_smul, smul_smul,
          smul_eq_mul, smul_eq_mul]
    simpa only [eq] using h.convex.2 (mem_univ (x + a • d)) (mem_univ (x + b • d)) hu hv huv
  have ht := hc.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) zero_lt_one (h.line x d 0)
  simpa [slope_def_field, d] using ht

theorem Smooth.descent (h : Smooth f g) (x d : E) :
    f (x + d) ≤ f x + ⟪g x, d⟫ + ‖d‖ ^ 2 / 2 := by
  let F (t : ℝ) := f (x + t • d) - t * ⟪g x,d⟫ - t^2 * (‖d‖^2 / 2)
  have hd (t : ℝ) : HasDerivAt F
      (⟪g (x+t • d),d⟫ - ⟪g x,d⟫ - t*‖d‖^2) t := by
    convert ((h.line x d t).sub ((hasDerivAt_id' t).mul_const ⟪g x,d⟫)).sub
      (((hasDerivAt_id' t).pow 2).mul_const (‖d‖^2 / 2)) using 1
    ring
  have hanti : AntitoneOn F (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) ?_
    intro t ht
    have ht0 : 0 ≤ t := (interior_subset ht : t ∈ Icc (0:ℝ) 1).1
    have hl := (real_inner_le_norm (g (x+t • d) - g x) d).trans
      (mul_le_mul_of_nonneg_right (h.lip (x+t • d) x) (norm_nonneg d))
    rw [inner_sub_left, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at hl
    linarith
  have he := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp [F] at he
  linarith

theorem Smooth.defect (h : Smooth f g) : IsOneSmoothConvex f g := by
  intro x y
  let d := g x - g y
  have ha := h.support x (y+d)
  rw [add_sub_right_comm, inner_add_right] at ha
  have he : ⟪g x,d⟫ - ⟪g y,d⟫ = ‖d‖^2 := by
    rw [← inner_sub_left]; exact real_inner_self_eq_norm_sq d
  unfold coerciveDefect
  change 0 ≤ f y - f x - ⟪g x, y-x⟫ - 1/2 * ‖d‖^2
  linarith [h.descent y d]

theorem smooth_of_defect (h : IsOneSmoothConvex f g) : Smooth f g := by
  have supp (x y : E) : ⟪g x, y-x⟫ ≤ f y - f x := by
    have hh := h x y
    unfold coerciveDefect at hh
    linarith [sq_nonneg ‖g x - g y‖]
  have lip (x y : E) : ‖g x - g y‖ ≤ ‖x - y‖ := by
    have a := h x y
    have b := h y x
    unfold coerciveDefect at a b
    rw [norm_sub_rev (g y) (g x)] at b
    rw [← neg_sub x y, inner_neg_right] at a
    have h1 := real_inner_le_norm (g x - g y) (x-y)
    rw [inner_sub_left] at h1
    by_contra! bad
    nlinarith [norm_nonneg (x-y)]
  refine ⟨⟨convex_univ, ?_⟩, ?_, lip⟩
  · intro x _ y _ a b ha hb hab
    let z := a • x + b • y
    have e : a * ⟪g z,x-z⟫ + b * ⟪g z,y-z⟫ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, smul_sub, smul_sub,
        sub_add_sub_comm, ← add_smul, hab, one_smul]
      exact (show ⟪g z,z-z⟫ = 0 by simp)
    change f z ≤ a * f x + b * f y
    linarith [mul_le_mul_of_nonneg_left (supp z x) ha, mul_le_mul_of_nonneg_left (supp z y) hb,
      congrArg (fun s => s * f z) hab]
  · intro x
    apply hasGradientAt_iff_isLittleO_nhds_zero.mpr
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0:E) hc] with d hd
    rw [Metric.mem_ball, dist_zero_right] at hd
    have a := supp x (x+d)
    have b := supp (x+d) x
    rw [add_sub_cancel_left] at a
    rw [← neg_sub (x+d) x, add_sub_cancel_left, inner_neg_right] at b
    have e := (real_inner_le_norm (g (x+d)-g x) d).trans
      (mul_le_mul_of_nonneg_right (lip (x+d) x) (norm_nonneg d))
    rw [inner_sub_left, add_sub_cancel_left] at e
    dsimp
    rw [abs_of_nonneg (by linarith : 0 ≤ f (x+d) - f x - ⟪g x,d⟫)]
    linarith [mul_le_mul_of_nonneg_right hd.le (norm_nonneg d)]

end
end C35b
