import C35b.Disk
/- A short feasible chord gives the angular separation estimate without differentiating
   the projection at the endpoints of the circular arc. -/
noncomputable section
namespace C35b.Bend
open Set Filter
variable {e p q u w x y : ℝ}

def project (he : Small e) (u w : ℝ) : ℝ × ℝ := (exists_best he u w).choose

theorem projected (he : Small e) (u w : ℝ) :
    Best e u w (project he u w).1 (project he u w).2 :=
  (exists_best he u w).choose_spec

theorem continuous_project (he : Small e) :
    Continuous (fun z : ℝ×ℝ => project he z.1 z.2) := by
  apply LipschitzWith.continuous (K := 2)
  apply LipschitzWith.of_dist_le_mul
  intro z z'
  have hh := (projected he z.1 z.2).control (projected he z'.1 z'.2)
  rw [Prod.dist_eq,Prod.dist_eq]
  simp only [Real.dist_eq, NNReal.coe_ofNat]
  let d := max |z.1-z'.1| |z.2-z'.2|
  have h1 : (z.1-z'.1)^2 ≤ d^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (z.1-z'.1))
      (show |z.1-z'.1| ≤ d from le_max_left _ _) 2
  have h2 : (z.2-z'.2)^2 ≤ d^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (z.2-z'.2))
      (show |z.2-z'.2| ≤ d from le_max_right _ _) 2
  have hd : 0 ≤ d := (abs_nonneg _).trans (le_max_left ..)
  have H {x y : ℝ} (hh : x^2 + y^2 ≤ (z.1-z'.1)^2+(z.2-z'.2)^2) : |x| ≤ 2*d :=
    abs_le.mpr (by constructor <;> nlinarith [sq_nonneg y])
  exact max_le (H hh) (H ((add_comm _ _).le.trans hh))

theorem Allowed.chord (h : Allowed e p q) (he : Small e) (hp : 0 < p) (hq : 0 < q) :
    ∃ t : ℝ, 0 < t ∧ Allowed e (p+(q+e/2)*t) (q-p*t) := by
  have he0 := he.1
  let A := (q+e/2)^2 + p^2
  have hA : 0 < A := by unfold A; positivity
  let t := min (q/p) (e*p/A)
  have ht : 0 < t := by unfold t; positivity
  have hpt : p*t ≤ q := (le_div_iff₀' hp).mp (min_le_left ..)
  have hAt : t*A ≤ e*p := (le_div_iff₀ hA).mp (min_le_right ..)
  refine ⟨t,ht,by positivity,sub_nonneg.mpr hpt,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (sub_le_self q (mul_pos hp ht).le) he0.le).trans
      (h.cone.trans (le_add_of_nonneg_right (by positivity)))
  · have ht2 := mul_le_mul_of_nonneg_right hAt ht.le
    unfold A at ht2
    linarith [h.disk]

def slack (e : ℝ) := e/(2*(1+e))
def direction (e u w : ℝ) := (w+e)/u
def bound (e s : ℝ) := max 0 (s - slack e)

theorem slack_pos (he : Small e) : 0 < slack e := by
  have := he.1; unfold slack; positivity

theorem tangent (h : Best e u w p q) (he : Small e) (hp : 0 < p) (hq : 0 < q) :
    (q+e/2)*(u-p) ≤ p*(w-q) := by
  obtain ⟨t,ht,hz⟩ := h.toAllowed.chord he hp hq
  apply le_of_mul_le_mul_right _ ht
  linarith [h.normal hz]

theorem Best.angle (h : Best e u w p q) (he : Small e) (hu : e ≤ u) :
    q ≤ bound e (direction e u w) * p := by
  have he0 := he.1
  have hp := he0.trans_le (h.first he hu)
  have hu0 := he0.trans_le hu
  by_cases hq : q ≤ 0
  · exact hq.trans (mul_nonneg (le_max_left _ _) hp.le)
  have ht := tangent h he hp (not_le.mp hq)
  have ha : slack e * p ≤ e/2 := by
    apply (mul_le_mul_of_nonneg_left (h.toAllowed.pmax he) (slack_pos he).le).trans
    unfold slack
    exact le_of_eq (by field_simp)
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le)
  have hd : direction e u w * u = w+e := div_mul_cancel₀ _ hu0.ne'
  apply le_of_mul_le_mul_right _ hu0
  linarith [mul_le_mul_of_nonneg_right ha hu0.le,congrArg (· * p) hd, mul_pos he0 hp]

theorem Best.start (h : Best e u w p q) (he : Small e) (hu : e ≤ u)
    (hl : w+e ≤ slack e * u) : q = 0 := by
  have hh := (div_le_iff₀ (he.1.trans_le hu)).mpr hl
  have hb := h.angle he hu
  rw [bound,direction,max_eq_left (sub_nonpos.mpr hh),zero_mul] at hb
  exact le_antisymm hb h.q0

theorem score_gap (h : Best e u w p q) (ha : Allowed e x y) :
    score u w x y + ((p-x)^2+(q-y)^2)/2 ≤ score u w p q := by
  unfold score
  linarith [h.normal ha]

end C35b.Bend
