module

public import PerfectPowerGaps.Reduction
public import PerfectPowerGaps.Upper

/-!
# Lower bound and exact exponent, parametrized by the abc inequality
-/

@[expose] public section

open Filter
open scoped Filter

namespace PerfectPowerGaps

theorem log_base {a i m y : ℕ} (ha : 0 < a) (hi : m ≤ i) (h : a^i ≤ y) :
    m * Real.log (a : ℝ) ≤ Real.log (y : ℝ) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h' : (a : ℝ)^m ≤ y := by exact_mod_cast (Nat.pow_le_pow_right ha hi).trans h
  simpa only [Real.log_pow] using Real.log_le_log (pow_pos ha' m) h'

theorem square_spacing {a b : ℕ} (lt : a^2 < b^2) :
    b ≤ b^2 - a^2 := by
  have hh : a < b := lt_of_not_ge fun h => lt.not_ge (Nat.pow_le_pow_left h 2)
  have h' : b ≤ b*(b-a) := Nat.le_mul_of_pos_right b (Nat.sub_pos_of_lt hh)
  rw [Nat.mul_sub] at h'
  have h'' := Nat.mul_le_mul_right a hh.le
  simp only [pow_two]
  omega

theorem square_log {a b : ℕ} (lt : a^2 < b^2) :
    (1/2 : ℝ) * Real.log ((b^2 : ℕ) : ℝ) ≤ Real.log ((b^2-a^2 : ℕ) : ℝ) := by
  have hb : 0 < b := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at lt
  have h := Real.log_le_log (show (0 : ℝ) < b by exact_mod_cast hb)
    (show (b : ℝ) ≤ ((b^2-a^2 : ℕ) : ℝ) by exact_mod_cast square_spacing lt)
  rw [Nat.cast_pow, Real.log_pow]
  norm_num
  linarith

/-- A uniform inequality given any upper bound on the sum of the logarithms of the bases. -/
theorem lower_with_bases {η K t : ℝ} (hη : 0 ≤ η) (hK : 1 ≤ K) (habc : AbcAt η K)
    {x y a b i j : ℕ} (ha : 0 < a) (hb : 0 < b) (hx : x = a^i) (hy : y = b^j)
    (lt : x < y)
    (bases : Real.log (a : ℝ) + Real.log (b : ℝ) ≤ (1-t)*Real.log (y : ℝ)) :
    (t-η)*Real.log (y : ℝ) ≤ Real.log K + Real.log ((y-x : ℕ) : ℝ) := by
  have main := reduced_abc hη hK habc ha hb hx hy lt
  have y1 : (1 : ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  have pos := mul_nonneg hη (Real.log_nonneg y1)
  by_cases h : t * Real.log (y : ℝ) ≤ Real.log ((y-x : ℕ) : ℝ)
  · linarith only [pos,h,Real.log_nonneg hK]
  · have hh : Real.log (a : ℝ) + Real.log ((y-x : ℕ) : ℝ) + Real.log (b : ℝ) ≤
        Real.log (y : ℝ) := by linarith only [bases,h]
    linarith only [main,bases,mul_le_mul_of_nonneg_left hh hη]

theorem lower_pair {η K : ℝ} (hη : 0 ≤ η) (hK : 1 ≤ K) (habc : AbcAt η K)
    {x y : ℕ} (hx : x ∈ powers) (hy : y ∈ powers) (lt : x < y) :
    (1/6-η)*Real.log (y : ℝ) ≤ Real.log K + Real.log ((y-x : ℕ) : ℝ) := by
  have ly := log_pos_of_power hy
  obtain ⟨a,i,ha,hi,rfl⟩ := hx
  obtain ⟨b,j,hb,hj,rfl⟩ := hy
  have a0 : 0 < a := by omega
  have b0 : 0 < b := by omega
  by_cases hs : i = 2 ∧ j = 2
  · rcases hs with ⟨rfl,rfl⟩
    linarith only [ly, square_log lt, Real.log_nonneg hK, mul_nonneg hη ly.le]
  apply lower_with_bases (t:=1/6) hη hK habc a0 b0 rfl rfl lt
  rcases (show 3 ≤ i ∨ 3 ≤ j by omega) with h | h
  · have H := log_base a0 h lt.le
    have G := log_base b0 hj le_rfl
    norm_num at H G ⊢
    linarith
  · have H := log_base a0 hi lt.le
    have G := log_base b0 h le_rfl
    norm_num at H G ⊢
    linarith

theorem lower_eventually (input : AbcInput) {r : ℝ} (hr : r < 1/6) :
    ∀ᶠ x in alongPowers, r ≤ score x := by
  rw [alongPowers, eventually_inf_principal]
  by_cases hr0 : r ≤ 0
  · exact Eventually.of_forall fun _ hx => hr0.trans (score_nonneg hx)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hr)
  let η : ℝ := 1 / ((n:ℝ)+1)
  obtain ⟨K,hK,hin⟩ := input n
  have t0 : 0 < 1/6-η-r := by unfold η; linarith
  filter_upwards [big_logs (Real.log K / (1/6-η-r))] with x hx hx'
  have low := lower_pair (η:=η) (by unfold η; positivity) hK hin hx' (next_spec x).2 (next_spec x).1
  have xl : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by have := two_le_power hx'; omega)
  have hm := Real.log_le_log xl (by exact_mod_cast (next_spec x).1.le : (x : ℝ) ≤ nextPower x)
  have ht := (div_le_iff₀ t0).1 hx
  rw [score, le_div_iff₀ (log_pos_of_power hx')]
  unfold gap
  linarith only [low,ht,mul_le_mul_of_nonneg_left hm (show 0 ≤ 1/6-η by linarith)]

theorem exact_of_abc (input : AbcInput) : exponent = 1/6 := by
  refine le_antisymm exponent_le ?_
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := exists_between h
  exact hr.not_ge (le_liminf_of_le score_cobounded (lower_eventually input hr'))

end PerfectPowerGaps
