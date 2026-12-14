import C35b.Orbit
noncomputable section
namespace C35b.Bend.Arc
open Finset
variable {S : List Step} {l t : ℕ} {e a U W : ℝ} (b : Arc S l e a U W)

theorem falling (ht : l ≤ t) : b.z t ≤ 0 := by
  induction t,ht using Nat.le_induction with
  | base => exact b.hz.le
  | succ t ht ih =>
    exact b.h₂.fall (fun i => div_nonneg (b.opt i).q0 (by norm_num)) ht ih

def Down (i : ℕ) :=
  b.v i ≤ 0 ∧ -b.z i ≤ bound e (direction e (b.u i) (b.w i)) * (-b.v i) ∧
    0 ≤ direction e (b.u i) (b.w i) ∧ top e + e ≤ potential e (b.u i) (b.w i)

theorem down_step (he : Small e) (hi : l ≤ t) (hu : e ≤ b.u t) (hu' : e ≤ b.u (t+1))
    (hd : b.Down t) : b.Down (t+1) := by
  obtain ⟨hv,hz,hs,hpot⟩ := hd
  let R := bound e (direction e (b.u t) (b.w t))
  have hv' := b.h₁.fall (fun i => div_nonneg (b.opt i).p0 (by norm_num)) hi hv
  have hz' : -b.z (t+1) ≤ R * (-b.v (t+1)) := by
    rw [b.h₁.kick t hi,b.h₂.kick t hi]
    unfold R
    linarith [mul_le_mul_of_nonneg_left hz (beta_pos S (t+1)),
      mul_le_mul_of_nonneg_left ((b.opt t).angle he hu) (eta_pos S (t+1))]
  have hdec : b.u (t+1) ≤ b.u t := by rw [b.h₁.drift t hi]; linarith
  have hdir : b.w t-b.w (t+1) ≤ R*(b.u t-b.u (t+1)) := by
    rw [b.h₁.drift t hi,b.h₂.drift t hi]; linarith
  obtain ⟨hm,hp⟩ := turn_step he (he.1.trans_le hu) (he.1.trans_le hu') hdec hs hdir
  exact ⟨hv', hz'.trans (mul_le_mul_of_nonneg_right (bound_mono e hm) (neg_nonneg.mpr hv')),
    hs.trans hm, hpot.trans hp⟩

theorem turn (he : Small e) (ht : l ≤ t) (hw : W = top e)
    (h0 : e ≤ b.u l) (h1 : W+e ≤ slack e * b.u l) (h2 : e ≤ b.u t) :
    1 < b.w t := by
  have hx {j : ℕ} (hi : l ≤ j) (hj : j ≤ t) := b.inner_min h0 h2 hi hj
  have hall (i) (hi : l ≤ i) (hit : i ≤ t) :
      (b.u l ≤ b.u i ∧ b.w i = top e ∧ b.z i = 0) ∨ b.Down i := by
    induction i,hi using Nat.le_induction with
    | base => exact Or.inl ⟨le_rfl,b.hw.trans hw,b.hz⟩
    | succ i hi ih =>
      have hlt := Nat.le_of_succ_le hit
      rcases ih hlt with ⟨hu,hwi,hzi⟩|hd
      · have hq := (b.opt i).start he (h0.trans hu)
          (by rw [hwi,← hw]; exact h1.trans (mul_le_mul_of_nonneg_left hu (slack_pos he).le))
        have hz' : b.z (i+1) = 0 := by rw [b.h₂.kick i hi,hzi,hq]; ring
        have hw' : b.w (i+1) = top e := by rw [b.h₂.drift i hi,hwi,hz',add_zero]
        rcases le_total 0 (b.v (i+1)) with hv|hv
        · exact Or.inl ⟨by rw [b.h₁.drift i hi]; linarith,hw',hz'⟩
        · have hup := he.1.trans_le (hx (Nat.le_succ_of_le hi) hit)
          right
          refine ⟨hv, ?_, ?_, ?_⟩
          · rw [hz',neg_zero]; exact mul_nonneg (bound_pos _ _) (neg_nonneg.mpr hv)
          · rw [hw']; exact div_nonneg (by linarith [top_gt he,he.1]) hup.le
          · rw [hw']; exact potential_start he hup
      · exact Or.inr (b.down_step he hi (hx hi hlt) (hx (Nat.le_succ_of_le hi) hit) hd)
  rcases hall t ht le_rfl with h|h
  · rw [h.2.1]; exact top_gt he
  exact potential_end he h2 h.2.2.2

theorem stop (he : Small e) (ht : l ≤ t) (h0 : e ≤ b.u l) (h1 : e ≤ b.u t) :
    b.u t ≤ (reach S l t - a)*U-W/e - e * charge S l t / 2 := by
  rw [b.wu ht]
  apply sub_le_sub le_rfl
  unfold charge
  rw [mul_sum,sum_div]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hi
  have hp := (b.opt (i-1)).first he (b.inner_min h0 h1 (by omega) (by omega))
  linarith [mul_le_mul_of_nonneg_left hp (loadW_pos S t i)]

end C35b.Bend.Arc
