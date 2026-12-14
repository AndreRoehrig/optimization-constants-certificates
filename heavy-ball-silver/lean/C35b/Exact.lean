import C35b.Combine

noncomputable section
namespace C35b
open Grid Real Filter

theorem levels_bound {T : ℕ} (ht : 1 ≤ T) (hl : 1 ≤ log T) :
    (levels T:ℝ) ≤ (1/log 2 + 1)*log T := by
  have hp := log_pos (show (1:ℝ) < 2 by norm_num)
  have hh := Nat.pow_log_le_self 2 (by omega : T ≠ 0)
  have hn : (2:ℝ)^Nat.log 2 T ≤ T := by exact_mod_cast hh
  have hq := log_le_log (by positivity) hn
  rw [log_pow] at hq
  unfold levels
  push_cast
  have h1 := (le_div_iff₀ hp).mpr hq
  rw [add_mul,one_div,← div_eq_inv_mul]
  linarith

theorem bill_bound {S : List Step} {A : ℝ} (ha : 0 < A)
    (ht : A+4 ≤ S.length) (hh : total S ≤ A*(S.length:ℝ)^9) :
    bill S ≤ 44*log S.length := by
  let T := (S.length:ℝ)
  have hp : 1 ≤ T := by unfold T; linarith
  have hz : 0 < T := by linarith
  have h0 : (2+total S) ≤ T^10 := by
    rw [pow_succ]
    change total S ≤ A*T^9 at hh
    change A+4 ≤ T at ht
    linarith [one_le_pow₀ (n:=9) hp,mul_le_mul_of_nonneg_left ht (pow_nonneg hz.le 9)]
  have h1 : 4*(1+total S) ≤ T^11 := by
    rw [pow_succ]
    exact mul_comm (4:ℝ) _ ▸ mul_le_mul (by linarith : 1+total S ≤ T^10)
      (show 4 ≤ T by unfold T; linarith) (by norm_num) (by positivity)
  have h2 : (2+total S)*T ≤ T^11 := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right h0 hz.le
  have h3 := log_le_log (by linarith [total_pos S]) h1
  have h4 := log_le_log (mul_pos (by linarith [total_pos S]) hz) h2
  rw [log_pow] at h3 h4
  unfold bill
  change 2*log (4*(1+total S))+2*log ((2+total S)*T) ≤ 44*log T
  norm_num at h3 h4
  linarith

theorem local_estimate : LocalEstimate := by
  intro A ha
  let c := 1/log 2 + 1
  have hc : 0 < c := by have := log_pos (show (1:ℝ) < 2 by norm_num); unfold c; positivity
  have ht := tax_pos
  refine ⟨7+45*c*tax,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),logT.eventually (eventually_ge_atTop 1),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (A+4))] with T hT hl hA
  intro S hS hw hf l h hp ho hn hk
  subst T
  have H : Block S l h := ⟨hp,ho,hn,hk⟩
  apply (H.cost hw).trans
  have hb := bill_bound ha hA hf
  have h1 : 1+bill S ≤ 45*log S.length := by linarith
  have h2 := mul_le_mul (levels_bound hT hl) (mul_le_mul_of_nonneg_left h1 ht.le)
    (mul_nonneg ht.le (by linarith [bill_nn hT])) (show 0 ≤ c*log S.length from
      mul_nonneg hc.le (zero_le_one.trans hl))
  change (levels S.length:ℝ)*(tax*(1+bill S)) ≤ c*log S.length*(tax*(45*log S.length)) at h2
  linarith [one_le_pow₀ (n := 4) hl,mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hl (show 2 ≤ 4 by decide)) (mul_pos hc ht).le]

/-- The exact minimax last-iterate exponent, with no restriction on dimension,
nonnegative stepsizes and momenta in the closed interval [0,1]. -/
theorem exact_exponent : exponent = Real.log (1+√2) / Real.log 2 :=
  Bend.exact_of_local local_estimate

end C35b
