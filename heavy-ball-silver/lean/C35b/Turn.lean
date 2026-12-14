import C35b.Projection
/- A multiplicative invariant for the descent in the two-dimensional link. -/
noncomputable section
namespace C35b.Bend
open Real
variable {e u w U W s t : ℝ}

def potential (e u w : ℝ) := (w+e) * exp (direction e u w / slack e)

theorem bound_pos (e s) : 0 ≤ bound e s := le_max_left _ _
theorem bound_mono (e : ℝ) (h : s ≤ t) : bound e s ≤ bound e t :=
  max_le_max le_rfl (sub_le_sub h (le_refl (slack e)))

theorem bound_le (he : Small e) (hs : 0 ≤ s) : bound e s ≤ s :=
  max_le hs (sub_le_self _ (slack_pos he).le)

theorem direction_mul (hu : 0 < u) (w e) : direction e u w * u = w+e :=
  div_mul_cancel₀ _ hu.ne'

theorem turn_step (he : Small e) (hu : 0 < u) (hU : 0 < U) (hdec : U ≤ u)
    (hs : 0 ≤ direction e u w)
    (h : w-W ≤ bound e (direction e u w) * (u-U)) :
    direction e u w ≤ direction e U W ∧ potential e u w ≤ potential e U W := by
  let d := slack e
  let s := direction e u w
  let t := direction e U W
  have hd : 0 < d := slack_pos he
  have ha : s*u = w+e := direction_mul hu w e
  have hb : t*U = W+e := direction_mul hU W e
  have ht : s ≤ t := by
    apply le_of_mul_le_mul_right _ hU
    have h1 : w-W ≤ s*(u-U) := h.trans (mul_le_mul_of_nonneg_right (bound_le he hs)
      (sub_nonneg.mpr hdec))
    linarith
  refine ⟨ht,?_⟩
  change (w+e) * exp (s/d) ≤ (W+e)* exp (t/d)
  have hwp : 0 ≤ w+e := ha ▸ mul_nonneg hs hu.le
  by_cases hsmall : s ≤ d
  · have hz : bound e (direction e u w) = 0 := max_eq_left (sub_nonpos.mpr hsmall)
    rw [hz,zero_mul] at h
    exact mul_le_mul (by linarith) (exp_le_exp.mpr (div_le_div_of_nonneg_right ht hd.le))
      (exp_pos _).le (by linarith)
  have hz : bound e (direction e u w) = s-d := max_eq_right (sub_nonneg.mpr (le_of_not_ge hsmall))
  rw [hz] at h
  have hstep : u ≤ U * exp ((t-s)/d) := by
    have h1 : (u-U)/U ≤ (t-s)/d := by
      rw [div_le_div_iff₀ hU hd]
      linarith
    have h2 : 1 + (u-U)/U ≤ exp ((t-s)/d) := by linarith [add_one_le_exp ((t-s)/d)]
    have h3 := mul_le_mul_of_nonneg_right h2 hU.le
    rw [add_mul,one_mul,div_mul_cancel₀ _ hU.ne'] at h3
    linarith
  have hsu : s*u ≤ t*(U * exp ((t-s)/d)) :=
    mul_le_mul ht hstep hu.le (hs.trans ht)
  calc
    _ = s*u*exp (s/d) := by rw [ha]
    _ ≤ t*(U * exp ((t-s)/d))*exp (s/d) := mul_le_mul_of_nonneg_right hsu (exp_pos _).le
    _ = (t*U) * exp ((t-s)/d + s/d) := by rw [exp_add]; ring
    _ = _ := by rw [show (t-s)/d + s/d = t/d by ring,hb]

def top (e : ℝ) := (1+e) * exp (((1+e)/e)/slack e) + 2

theorem top_gt (he : Small e) : 1 < top e := by
  have hh := he.1
  unfold top
  linarith [show 0 < (1+e) * exp (((1+e)/e)/slack e) by positivity]

theorem potential_start (he : Small e) (hu : 0 < u) :
    top e + e ≤ potential e u (top e) := by
  have hp : 0 < top e + e := add_pos (zero_lt_one.trans (top_gt he)) he.1
  exact le_mul_of_one_le_right hp.le
    (one_le_exp_iff.mpr (div_nonneg (div_pos hp hu).le (slack_pos he).le))

theorem potential_end (he : Small e) (hu : e ≤ u) (hh : top e + e ≤ potential e u w) :
    1 < w := by
  by_contra! h
  have h1 := he.1
  have hb : direction e u w ≤ (1+e)/e := by
    apply (div_le_div_of_nonneg_right (show w+e ≤ 1+e by linarith) (h1.trans_le hu).le).trans
    exact div_le_div_of_nonneg_left (by linarith) h1 hu
  have hm := exp_le_exp.mpr (div_le_div_of_nonneg_right hb (slack_pos he).le)
  have h2 := mul_le_mul (show w+e ≤ 1+e by linarith) hm (exp_pos _).le (by linarith)
  unfold potential top at hh
  linarith

end C35b.Bend
