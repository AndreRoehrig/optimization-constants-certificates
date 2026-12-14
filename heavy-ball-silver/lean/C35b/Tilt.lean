import C35b.Table
noncomputable section
namespace C35b.Grid
def liftSize : ℝ := 1/100000000000000000000
theorem lift_pos : 0 < liftSize := by norm_num [liftSize]
theorem lift_small : liftSize ≤ 1/100 := by norm_num [liftSize]

namespace Pulse

theorem inclined {x y z w μ h L : ℝ} (hn : 0 < μ) (hm : μ ≤ 1/8) (hh : 0 ≤ h)
    (he : (1+h)*max 0 x*(h*L) ≤
      ((max 0 x-max 0 y)^2+(max 0 z-max 0 w)^2)/4) :
    μ/2*(((1+h)*max 0 x)^2+(max 0 z)^2) +
    (1+h)*(μ*max 0 x)*((1+h)*(y-x)+h*L) + μ*max 0 z*(w-z) +
    2*(((1+h)*(μ*max 0 x)-(1+h)*(μ*max 0 y))^2+(μ*max 0 z-μ*max 0 w)^2) ≤
    μ/2*(((1+h)*max 0 y)^2+(max 0 w)^2) := by
  let A := max 0 x-max 0 y
  let B := max 0 z-max 0 w
  have h1 := mul_le_mul_of_nonneg_left (hinge_pair x y) (show 0 ≤ μ*(1+h)^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left (hinge_pair z w) hn.le
  have h3 := mul_le_mul_of_nonneg_left he hn.le
  have h4 := mul_nonneg (mul_nonneg hn.le (sub_nonneg.mpr hm))
    (show 0 ≤ (1+h)^2*A^2+B^2 by positivity)
  have h5 := mul_nonneg (show 0 ≤ μ*(2*h+h^2) by positivity) (sq_nonneg A)
  unfold A B at h4; unfold A at h5
  linarith only [h1,h2,h3,h4,h5]
end Pulse
end C35b.Grid

noncomputable section
namespace C35b.Grid.Pulse.Phase
variable {D : Grid} {μ P : ℝ} {a b i j u : ℕ}
variable {z : D.Pulse μ u} {p : D.Pulse μ a} {q : D.Pulse μ b}
  {r : z.Return} {s : p.Return} {t : q.Return} (H : Phase r s t P)
include H

theorem tilt_error (ha : a ≤ j) (i : ℕ) :
    (1+liftSize/P)*max 0 (p.y i)*(liftSize/P*(D.x i-D.x j)) ≤
      ((max 0 (p.y i)-max 0 (p.y j))^2+(max 0 (q.y i)-max 0 (q.y j))^2)/4 := by
  have hp : 0 < P := by linarith [H.big]
  have hh := div_pos lift_pos hp
  by_cases hi : 0 < p.y i
  · rcases le_or_gt i j with hj|hj
    · refine le_trans (b := (0:ℝ)) ?_ (by positivity)
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos hh.le (sub_nonpos.mpr (D.inc.monotone hj)))
    have hu : i < s.n := not_le.mp fun h => hi.not_ge (p.coast s.after s.endpos h).2.2
    have hc := H.close
    unfold Return.len at hc
    have hy : max 0 (p.y i) ≤ 2*P := by
      rw [max_eq_right hi.le]; linarith [H.big,s.prior hu,p.up i]
    have hv : 1+liftSize/P ≤ 2 := by
      linarith [(div_le_iff₀ hp).mpr (show liftSize ≤ 1*P by linarith [H.big,lift_small])]
    have hz := mul_le_mul_of_nonneg_right (mul_le_mul hv hy (le_max_left _ _) (by norm_num))
      (mul_nonneg hh.le (sub_nonneg.mpr (D.inc.monotone hj.le)))
    have heq : 2*(2*P)*(liftSize/P*(D.x i-D.x j)) = 4*liftSize*(D.x i-D.x j) := by field_simp; ring
    rw [heq] at hz
    apply hz.trans
    unfold liftSize
    linarith [H.separate_sq hi ha hj,D.inc hj]
  · rw [max_eq_left (not_lt.mp hi),mul_zero,zero_mul]
    positivity

def tilted (hm : μ ≤ 1/8) (h : Phase r s t P) : Table D a t.n where
  u := flight s le_rfl (by
    apply D.inc.le_iff_le.mp
    have he := D.hi (s.n-1)
    rw [Nat.sub_add_cancel (by have := s.after; omega)] at he
    linarith [h.lasts,h.big,t.upper,s.lower])
    (div_nonneg lift_pos.le (by linarith [h.big] : 0 ≤ P))
  v := flight t h.later.le le_rfl (le_refl 0)
  f i := μ/2*(((1+liftSize/P)*max 0 (p.y i))^2+(max 0 (q.y i))^2)
  zero := by
    have hn := (q.init a h.later.le).1
    simp [p.initial,hn,max_eq_left (sub_nonpos.mpr (D.inc h.later).le)]
  support := by
    intro i j _ _ hj _
    have hp : 0 < P := by linarith [h.big]
    have hh := inclined p.pos hm (div_pos lift_pos hp).le (h.tilt_error hj i)
    simp only [flight,g]
    linarith only [hh]
end C35b.Grid.Pulse.Phase
