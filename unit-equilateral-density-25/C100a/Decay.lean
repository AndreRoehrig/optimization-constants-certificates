module

public import C100a.Energy
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace C100a
noncomputable section

def envelope (W : Wave) (x : ℝ) :=
  x*(W.J x ^ 2 + W.D x ^ 2) + W.J x * W.D x + W.J x ^ 2/(2*x)

theorem envelope_deriv (W : Wave) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (envelope W) (-(W.J x ^ 2)/(2*x^2)) x := by
  have a := W.hj x
  have b := W.hd x
  have h := (((hasDerivAt_id' x).mul ((a.pow 2).add (b.pow 2))).add (a.mul b)).add
    ((a.pow 2).div ((hasDerivAt_id' x).const_mul 2) (by positivity))
  convert h using 1
  · ext t; rfl
  · rw [show W.DD x = - W.J x - W.D x / x by linarith only [W.ode x hx]]
    simp only [Pi.add_apply,Pi.pow_apply]
    field_simp
    ring

theorem envelope_le (W : Wave) {x : ℝ} (hx : 1 ≤ x) : envelope W x ≤ envelope W 1 := by
  have h := rise (f:=envelope W) (g:=fun u => -(W.J u ^ 2)/(2*u^2)) (C:=0) hx
    (fun u hu => (envelope_deriv W u (by linarith [hu.1])).continuousAt.continuousWithinAt)
    (fun u hu => envelope_deriv W u (by linarith [hu.1]))
    (fun u _ => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  linarith

theorem envelope_one (W : Wave) {tbl : Jet.Table} (h : Jet.validate tbl = true)
    (size : tbl.size ≤ 40000) : envelope W 1 ≤ 1 := by
  have good := h
  simp only [Jet.validate,Bool.and_eq_true,decide_eq_true_eq,Jet.matchesAtOne] at good
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := good.1.2
  obtain ⟨u,v⟩ := Jet.approx_error W h size 0 good.1.1 1 ⟨by norm_num,le_rfl⟩
  simp only [Jet.approx,Jet.eval_one,Nat.cast_zero,zero_add,abs_le] at u v
  have ha' := (Int.cast_le (R:=ℝ)).mpr ha
  have hb' := (Int.cast_le (R:=ℝ)).mpr hb
  have hc' := (Int.cast_le (R:=ℝ)).mpr hc
  have hd' := (Int.cast_le (R:=ℝ)).mpr hd
  norm_num [Jet.factor] at ha' hb' hc' hd' u v
  have a : 74/100 ≤ W.J 1 := by linarith only [ha',u.1]
  have b : W.J 1 ≤ 78/100 := by linarith only [hb',u.2]
  have c : -46/100 ≤ W.D 1 := by linarith only [hc',v.1]
  have d : W.D 1 ≤ -42/100 := by linarith only [hd',v.2]
  unfold envelope
  have e := mul_le_mul a (neg_le_neg d) (by norm_num) (by linarith)
  nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ W.J 1) b,
    mul_self_le_mul_self (by linarith : 0 ≤ -W.D 1) (neg_le_neg c)]

theorem decay (W : Wave) (h : envelope W 1 ≤ 1) {x : ℝ} (hx : 1 ≤ x) :
    x * (W.J x)^2 ≤ 1 := by
  have px : 0 < x := by linarith
  refine le_trans ?_ ((envelope_le W hx).trans h)
  have expansion : envelope W x = x*(W.J x)^2 +
      ((2*x*W.D x + W.J x)^2 + W.J x^2)/(4*x) := by
    unfold envelope
    field_simp
    ring
  rw [expansion]
  exact le_add_of_nonneg_right (by positivity)

theorem wave_lipschitz (W : Wave) (x y : ℝ) : |W.J x - W.J y| ≤ |x-y| := by
  have step (a b : ℝ) (hab : a < b) : |W.J b - W.J a| ≤ b-a := by
    obtain ⟨z,_,hz⟩ := exists_hasDerivAt_eq_slope _ _ hab
      (fun w _ => (W.hj w).continuousAt.continuousWithinAt) (fun w _ => W.hj w)
    have bd := W.slope z
    rw [hz, abs_div, abs_of_pos (sub_pos.mpr hab), div_le_iff₀ (sub_pos.mpr hab), one_mul] at bd
    exact bd
  rcases lt_trichotomy x y with h|h|h
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_pos (sub_pos.mpr h)]
    exact step _ _ h
  · simp [h]
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact step _ _ h

end
end C100a
