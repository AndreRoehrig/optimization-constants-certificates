import C35b.Shoot

noncomputable section
namespace C35b.Bend
open Finset Selection
variable {S : List Step} {l j t : ℕ} {e a U W : ℝ}

theorem price_load (he : Small e) (S : List Step) (j : ℕ) :
    force S j ≤ prices (overhead e) S j + rewards e S j ∨ j = 0 := by
  by_cases h : j = 0
  · exact Or.inr h
  left
  have ho := overhead_ge he
  have hc := (charge_le he).trans ho
  have hc0 := zero_lt_one.trans_le hc
  have hw := weight_pos S j
  unfold rewards
  split
  · exact le_add_of_nonneg_left (zero_le_one.trans (prices_one hc S j))
  rename_i hx
  rw [prices,ite_eq_right h,add_zero,force,clip]
  rcases le_total 1 (eta S j) with h1|h1
  · rw [min_eq_left h1,mul_one]
    have hh := mul_le_mul_of_nonneg_left ((not_lt.mp hx).trans ho) hw
    linarith
  rw [min_eq_right h1]
  have hl := mul_nonneg hw (eta_pos S j)
  linarith [le_mul_of_one_le_left hl hc]

theorem price_start (he : Small e) (S : List Step) (l : ℕ)
    (hl : l = 0 ∨ 2/e < eta S l) :
    overhead e * mult S l ≤ prices (overhead e) S l := by
  have hc := zero_lt_one.trans_le ((charge_le he).trans (overhead_ge he))
  unfold mult prices
  split
  · exact (mul_one _).le
  rename_i h
  rw [clip,min_eq_left ((charge_le he).trans (hl.resolve_left h).le),mul_one]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hc.le

theorem price_interval (he : Small e) (S : List Step) (hl : l = 0 ∨ 2/e < eta S l)
    (ht : l ≤ t) :
    overhead e * mult S l + expense S l t ≤ seg (prices (overhead e) S) (rewards e S) l (t+1) := by
  have heq : Ioo l (t+1) = Ioc l t := by ext; simp
  rw [seg, ← insert_left_Ioo (show l < t+1 by omega), heq, sum_insert (by simp),add_assoc,
      ← sum_add_distrib]
  apply add_le_add (price_start he S _ hl)
  exact sum_le_sum fun i hi => (price_load he S i).resolve_right (by have := mem_Ioc.mp hi; omega)

theorem priced (he : Small e) (hl : l ≤ t) (ht : t ≤ S.length)
    (ha : 0 ≤ a) (ha' : a ≤ e) (hs : l = 0 ∨ 2/e < eta S l) :
    ∃ U W : ℝ, ∃ b : Arc S l e a U W, 0 < U ∧ 1 ≤ W ∧ b.u t = e ∧ b.w t = 1 ∧
      (∀ i, l ≤ i → i ≤ t → 0 < b.u i + W/e) ∧
      2 * mult S l * U ≤ loss e * seg (prices (overhead e) S) (rewards e S) l (t+1) := by
  obtain ⟨U,W,b,hU,hW,hceil,hu,hw⟩ := shoot S he hl ha ha'
  have h0 := he.1
  have hw0 := zero_lt_one.trans_le hW
  have hd := one_sub he
  have hh := ceil_pos he
  refine ⟨U,W,b,hU,hW,hu,hw,?_,?_⟩
  · intro i hi hit
    have hl0 : 0 < b.u l + W/e := by
      rw [b.hu,sub_add_cancel]; exact mul_pos (by linarith) hU
    have ht0 : 0 < b.u t + W/e := by rw [hu]; positivity
    rcases b.h₁.unimodal (fun j => div_nonneg (b.opt j).p0 (by norm_num)) hi hit with h|h
    · linarith
    · linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (price_interval he S hs hl) (loss_pos he).le)
  let R := reach S l t
  let m := mult S l
  let G := expense S l t
  have hR : 1 ≤ R := reach_ge _ hl
  have hmp : 0 < m := zero_lt_one.trans_le (mult_ge _ (hl.trans ht))
  have hgap : R*(1-e) ≤ R-a := by
    linarith [mul_le_mul_of_nonneg_right hR h0.le]
  have hh1 : (R-a)*U - W/e - (1+e)*charge S l t / 2 ≤ e := by
    exact (b.high he hl).2.2.2.trans_eq hu
  have hh2 : W/e ≤ (ceiling e/e) * R := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hceil h0.le
  have hi : 2 * (R*(1-e))*U ≤ 2*(e+ceiling e/e)*R + (1+e)*charge S l t := by
    linarith [mul_le_mul_of_nonneg_right hgap hU.le, mul_le_mul_of_nonneg_right hR h0.le]
  have ho : 2*(e+ceiling e/e) ≤ (1+e)*overhead e := by
    have hz := div_pos (by norm_num : (0:ℝ)<2) h0
    exact (le_add_of_nonneg_right hz.le).trans (le_mul_of_one_le_left
      (show 0 ≤ overhead e from hz.le.trans (overhead_ge he)) (by linarith))
  have hj : m*charge S l t ≤ R*G := charge_compare S ht l
  change 2*m*U ≤ (1+e)/(1-e)*(overhead e*m+G)
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hR)
  linarith [mul_le_mul_of_nonneg_right hi hmp.le,
      mul_le_mul_of_nonneg_right ho (mul_nonneg hmp.le (zero_le_one.trans hR)),
      mul_le_mul_of_nonneg_left hj (show 0 ≤ 1+e by linarith)]

end C35b.Bend
