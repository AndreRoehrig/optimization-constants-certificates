import C35b.Retention

noncomputable section
namespace C35b
open Finset Selection HeavyBallLowerBound Filter Real

def prices (C : ℝ) (S : List Step) (i : ℕ) : ℝ :=
  if i = 0 then C else C * (1 + weight S i * clip S i)

def rewards (e : ℝ) (S : List Step) (i : ℕ) : ℝ :=
  if 2/e < eta S i then force S i else 0

def factor (e : ℝ) := (1-e)^2/4

def Bending : Prop :=
  ∀ e ∈ Set.Ioo (0:ℝ) (1/10), ∃ C : ℝ, 2/e ≤ C ∧
    ∀ S : List Step, Witness (loss e) (factor e) (worst S) (prices C S) (rewards e S)
       0 (S.length + 1)

def LocalEstimate : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 < B ∧
    ∀ᶠ T : ℕ in atTop, ∀ S : List Step, S.length = T → worst S ≤ 1 →
      total S ≤ A * (T:ℝ)^9 → LocalCost S (B * log T ^ 4)

variable {e C : ℝ} {S : List Step}

theorem factor_pos (he : e ∈ Set.Ioo (0:ℝ) (1/10)) : 0 < factor e :=
  div_pos (sq_pos_of_pos (by linarith [he.2])) (by norm_num)

theorem factor_le (he : e ∈ Set.Ioo (0:ℝ) (1/10)) : factor e ≤ 1 := by
  unfold factor
  nlinarith [he.1,he.2]

theorem charge_le (he : e ∈ Set.Ioo (0:ℝ) (1/10)) : 1 ≤ 2 / e :=
  (le_div_iff₀ he.1).mpr (by linarith [he.2])

theorem rate_le (he : e ∈ Set.Ioo (0:ℝ) (1/10)) : (capacityNu (loss e))⁻¹ ≤ 2 := by
  have hcl : loss e ≤ 3 := (div_le_iff₀ (by linarith [he.2] : 0 < 1-e)).mpr (by linarith [he.2])
  have hq := sqrt_le_sqrt (show 1 + loss e ≤ 2^2 by linarith)
  rw [sqrt_sq (by norm_num : (0:ℝ) ≤ 2)] at hq
  rw [← rate_eq,rate,div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]
  have hh := log_le_log (show 0 < 1 + √(1 + loss e) by positivity)
      (show 1 + √(1 + loss e) ≤ 2^2 by linarith)
  simpa only [log_pow, Nat.cast_ofNat] using hh

theorem prices_one (hc : 1 ≤ C) (S : List Step) : ∀ i, 1 ≤ prices C S i := by
  intro i
  unfold prices
  split
  · exact hc
  · exact one_le_mul_of_one_le_of_one_le hc
      (le_add_of_nonneg_right (mul_nonneg (weight_pos S i) (clip_pos S i)))

theorem rewards_nn (e : ℝ) (S : List Step) : Nonnegative (rewards e S) := by
  intro i
  unfold rewards
  split
  · exact force_pos S i
  · exact le_rfl

theorem prices_sum (C : ℝ) (S : List Step) :
    ∑ i ∈ Ico 0 (S.length+1), prices C S i = C * (1 + S.length + clipped S) := by
  have eq : Ico 0 (S.length+1) = insert 0 (Icc 1 S.length) := by ext; simp; omega
  have he (i) (hi : i ∈ Icc 1 S.length) :
      prices C S i = C * (1 + weight S i * clip S i) := by
    unfold prices
    exact ite_eq_right (show i ≠ 0 by have := mem_Icc.mp hi; omega)
  rw [eq,sum_insert (by simp),sum_congr rfl he,← mul_sum,sum_add_distrib]
  simp [clipped,prices,add_assoc, mul_add]

theorem clipped_crude (S : List Step) : clipped S ≤ (S.length:ℝ)^2 := by
  have h (i) (hi : i ∈ Icc 1 S.length) : weight S i * clip S i ≤ S.length :=
    (mul_le_of_le_one_right (weight_pos S i) (clip_le S i)).trans
      (weight_le S i (mem_Icc.mp hi).1)
  simpa [clipped, sq] using sum_le_sum h

theorem prices_crude (he : e ∈ Set.Ioo (0:ℝ) (1/10)) (hc : 2/e ≤ C)
    (hS : 1 ≤ S.length) : cap (loss e) (prices C S) 0 (S.length+1) ≤
      (3*C)^2 * (S.length:ℝ)^4 := by
  have h1 : 1 ≤ C := (charge_le he).trans hc
  have h2 : (1:ℝ) ≤ S.length := by exact_mod_cast hS
  have hg := prices_one h1 S
  have hp := mass_pos (loss e) (fun i => zero_lt_one.trans_le (hg i)) (Nat.zero_lt_succ S.length)
  have hA : mass (loss e) (prices C S) 0 (S.length+1) ≤ 3*C*(S.length:ℝ)^2 := by
    refine (mass_le_sum (loss_pos he) hg _ _).trans ?_
    rw [prices_sum]
    have h' : 1 + (S.length:ℝ) + clipped S ≤ 3*(S.length:ℝ)^2 := by
      nlinarith [clipped_crude S]
    linarith [mul_le_mul_of_nonneg_left h' (zero_le_one.trans h1)]
  have hB : 1 ≤ 3*C*(S.length:ℝ)^2 :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ h2)
  apply (rpow_le_rpow hp.le hA (inv_pos.mpr (nu_pos (loss_pos he))).le).trans
  apply (rpow_le_rpow_of_exponent_le hB (rate_le he)).trans
  rw [Real.rpow_two]
  exact le_of_eq (by ring)

def allowance (e C : ℝ) := loss e / factor e * (3*C)^4 + C

theorem allowance_pos (he : e ∈ Set.Ioo (0:ℝ) (1/10)) (hc : 2/e ≤ C) : 0 < allowance e C :=
  add_pos_of_nonneg_of_pos (mul_nonneg (div_pos (loss_pos he) (factor_pos he)).le
    (by positivity)) (zero_lt_one.trans_le ((charge_le he).trans hc))

theorem polynomial (he : e ∈ Set.Ioo (0:ℝ) (1/10)) (hc : 2/e ≤ C)
    (hS : 1 ≤ S.length) (hM : worst S ≤ 1)
    (hw : Witness (loss e) (factor e) (worst S) (prices C S) (rewards e S) 0 (S.length+1)) :
    total S ≤ allowance e C * (S.length:ℝ)^9 := by
  have hc1 := (charge_le he).trans hc
  have hc0 := zero_lt_one.trans_le hc1
  have ht : (1:ℝ) ≤ S.length := by exact_mod_cast hS
  have hd := div_pos (loss_pos he) (factor_pos he)
  have hh (i : ℕ) (hi : i ∈ Icc 1 S.length) :
      force S i ≤ allowance e C * (S.length:ℝ)^8 := by
    obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
    rw [allowance, add_mul]
    by_cases hx : 2/e < eta S i
    · have hw' := weight_cap (loss_pos he) (prices_one hc1 S) (rewards_nn e S)
        hi1 (Nat.lt_succ_of_le hi2) (factor_pos he) hw hM (factor_le he)
      rw [rewards, ite_eq_left hx] at hw'
      refine hw'.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (cap_pos (loss e) (fun k => zero_lt_one.trans_le (prices_one hc1 S k))
          (Nat.zero_lt_succ S.length)).le (prices_crude he hc hS) 2) hd.le).trans ?_)
      exact le_trans (le_of_eq (by ring : loss e / factor e * ((3*C)^2 * (S.length:ℝ)^4)^2 =
          loss e / factor e * (3*C)^4 * (S.length:ℝ)^8)) (le_add_of_nonneg_right (by positivity))
    · apply le_add_of_nonneg_of_le (by positivity)
      rw [mul_comm C]
      exact mul_le_mul ((weight_le S i hi1).trans (le_self_pow₀ ht (by decide)))
        ((not_lt.mp hx).trans hc) (eta_pos S i) (by positivity)
  refine (sum_le_sum hh).trans ?_
  simp
  exact le_of_eq (by ring)

theorem reduction (hb : Bending) (hl : LocalEstimate) : Adversaries := by
  intro e he
  obtain ⟨C,hC,hW⟩ := hb e he
  obtain ⟨B,hB,hb⟩ := hl _ (allowance_pos he hC)
  have hc := (charge_le he).trans hC
  have hc' := zero_lt_one.trans_le hc
  refine ⟨factor e,C*(2+2*B),factor_pos he,by positivity,?_⟩
  filter_upwards [hb, eventually_ge_atTop 1,logT.eventually (eventually_ge_atTop 1)] with T hT ht hlg
  intro S hs hm
  subst T
  refine ⟨S.length+1,prices C S,rewards e S,Nat.zero_lt_succ _,prices_one hc S,rewards_nn e S,
    ?_,hW S⟩
  have hh := clipped_le S (by positivity) (hT S rfl hm (polynomial he hC ht hm (hW S)))
  have ht' : (1:ℝ) ≤ S.length := by exact_mod_cast ht
  have hhi := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) S.length) (one_le_pow₀ hlg (n:=4))
  rw [prices_sum,scale,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc'.le
  linarith

theorem exact_of_bending_and_local (hb : Bending) (hl : LocalEstimate) :
    exponent = Real.log (1+√2) / Real.log 2 := (reduction hb hl).exponent_eq

end C35b
