module

public import PerfectPowerGaps.Lower

/-!
# Small gaps determine the exponents and force adjacency

This file takes the same explicit abc input as the lower-bound proof.
-/

@[expose] public section

open Filter
open scoped Filter

namespace PerfectPowerGaps

def SquareCube (i j : ℕ) : Prop :=
  (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)

theorem square_spacing_log {x y : ℕ} (lt : x < y)
    (hx : ∃ a : ℕ, x = a^2) (hy : ∃ b : ℕ, y = b^2) :
    (1/2 : ℝ) * Real.log (y : ℝ) ≤ Real.log ((y-x : ℕ) : ℝ) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact square_log lt

private theorem is_square {a i : ℕ} (h : i = 2 ∨ i = 4) :
    ∃ b : ℕ, a^i = b^2 := by
  rcases h with rfl | rfl
  · exact ⟨a,rfl⟩
  · exact ⟨a^2, by ring⟩

theorem lower_other {η K : ℝ} (hη : 0 ≤ η) (hK : 1 ≤ K) (habc : AbcAt η K)
    {a b i j : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hi : 2 ≤ i) (hj : 2 ≤ j)
    (lt : a^i < b^j) (other : ¬ SquareCube i j) :
    (3/10-η)*Real.log ((b^j : ℕ) : ℝ) ≤ Real.log K + Real.log ((b^j-a^i : ℕ) : ℝ) := by
  have ly := log_pos_of_power (x:=b^j) ⟨b,j,hb,hj,rfl⟩
  have a0 : 0 < a := by omega
  have b0 : 0 < b := by omega
  by_cases hs : (i = 2 ∨ i = 4) ∧ (j = 2 ∨ j = 4)
  · have h := square_spacing_log lt (is_square hs.1) (is_square hs.2)
    linarith only [ly, h, Real.log_nonneg hK, mul_nonneg hη ly.le]
  apply lower_with_bases (t:=3/10) hη hK habc a0 b0 rfl rfl lt
  unfold SquareCube at other
  have h : (3 ≤ i ∧ 3 ≤ j) ∨ (2 ≤ i ∧ 5 ≤ j) ∨ (5 ≤ i ∧ 2 ≤ j) := by omega
  rcases h with ⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩ <;>
    have H := log_base a0 u lt.le <;>
    have G := log_base b0 v le_rfl <;>
    norm_num at H G ly ⊢ <;> linarith only [H,G,ly]

/-- The conclusion holds for every presentation of the two powers. -/
theorem small_pair_of_abc (input : AbcInput) {r : ℝ} (hr : r < 3/10) :
    ∀ᶠ x : ℕ in atTop, ∀ y a b i j : ℕ,
      2 ≤ a → 2 ≤ b → 2 ≤ i → 2 ≤ j → x = a^i → y = b^j → x < y →
      Real.log ((y-x : ℕ) : ℝ) < r * Real.log (x : ℝ) → SquareCube i j := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hr)
  let η : ℝ := 1 / ((n:ℝ)+1)
  obtain ⟨K,hK,hin⟩ := input n
  have t0 : 0 < 3/10-η-r := by unfold η; linarith
  filter_upwards [big_logs (Real.log K / (3/10-η-r))] with x hx y a b i j ha hb hi hj eqx eqy lt hs
  by_contra h
  have hx' : x ∈ powers := ⟨a,i,ha,hi,eqx⟩
  have hd : (1 : ℝ) ≤ ((y-x : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ y-x by omega)
  have hr0 : 0 < r := pos_of_mul_pos_left ((Real.log_nonneg hd).trans_lt hs)
    (log_pos_of_power hx').le
  have xl : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by have := two_le_power hx'; omega)
  have hm := Real.log_le_log xl (by exact_mod_cast lt.le : (x : ℝ) ≤ y)
  have ht := (div_le_iff₀ t0).1 hx
  subst x y
  have low := lower_other (η:=η) (by unfold η; positivity) hK hin ha hb hi hj lt h
  linarith only [low,hs,ht,mul_le_mul_of_nonneg_left hm (show 0 ≤ 3/10-η by linarith)]

def IsSquareAndCube (x y : ℕ) : Prop :=
  (∃ a b : ℕ, x = a^2 ∧ y = b^3) ∨ (∃ a b : ℕ, x = a^3 ∧ y = b^2)

/-- Every sufficiently large pair with difference below x^r is consecutive. -/
theorem structure_of_abc (input : AbcInput) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 3/10) :
    ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, x ∈ powers → y ∈ powers → x < y →
      Real.log ((y-x : ℕ) : ℝ) < r * Real.log (x : ℝ) →
        nextPower x = y ∧ IsSquareAndCube x y := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (small_pair_of_abc input hr)
  filter_upwards [eventually_ge_atTop N] with x hx y hp hq lt small
  obtain ⟨a,i,ha,hi,eqx⟩ := hp
  have ybound := next_le lt hq
  obtain ⟨b,j,hb,hj,eqy⟩ := hq
  have ij := hN x hx y a b i j ha hb hi hj eqx eqy lt small
  refine ⟨?_, ?_⟩
  · by_contra ne
    let z := nextPower x
    have xz : x < z := (next_spec x).1
    have zy : z < y := lt_of_le_of_ne ybound ne
    obtain ⟨c,k,hc,hk,eqz⟩ := (next_spec x).2
    have xs : Real.log ((z-x : ℕ) : ℝ) < r * Real.log (x : ℝ) :=
      lt_of_le_of_lt (Real.log_le_log
        (by exact_mod_cast (show 0 < z-x by omega))
        (by exact_mod_cast (show z-x ≤ y-x by omega))) small
    have xl : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by rw [eqx]; positivity)
    have hm := Real.log_le_log xl (by exact_mod_cast xz.le : (x : ℝ) ≤ z)
    have zs : Real.log ((y-z : ℕ) : ℝ) < r * Real.log (z : ℝ) :=
      lt_of_le_of_lt (Real.log_le_log
        (by exact_mod_cast (show 0 < y-z by omega))
        (by exact_mod_cast (show y-z ≤ y-x by omega)))
        (small.trans_le (mul_le_mul_of_nonneg_left hm hr0))
    have ik := hN x hx z a c i k ha hc hi hk eqx eqz xz xs
    have kj := hN z (hx.trans xz.le) y c b k j hc hb hk hj eqz eqy zy zs
    unfold SquareCube at ij ik kj
    omega
  · rcases ij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨a,b,eqx,eqy⟩
    · exact Or.inr ⟨a,b,eqx,eqy⟩


/-- The Pell construction eventually gives the actual next perfect power. -/
theorem pell_consecutive_of_abc (input : AbcInput) :
    ∀ᶠ z : ℕ in atTop, ∀ w : ℕ, 0 < w → z^2 + 1 = 2*w^2 →
      nextPower (pellCube z) = pellSquare z w ∧ gap (pellCube z) = 216*(2*z+11) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (structure_of_abc input (r:=1/4) (by norm_num) (by norm_num))
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0,
    big_logs (12 * Real.log 2808 + 1)] with z hn hz hl w hw heq
  obtain ⟨hzx,hx,hy,lt,h⟩ := pell_estimate hz hw heq
  have hm := Real.log_le_log (show (0 : ℝ) < z by exact_mod_cast hz)
    (show (z : ℝ) ≤ pellCube z by exact_mod_cast hzx)
  have eq := (hN _ (hn.trans hzx) _ hx hy lt (by linarith only [h,hl,hm])).1
  have id : pellSquare z w = pellCube z + 216*(2*z+11) := pell_identity z w heq
  exact ⟨eq, by rw [gap,eq,id,Nat.add_sub_cancel_left]⟩

/-- The usual Pillai conclusion, stated on the same domain as the exponent. -/
theorem pillai_of_abc (input : AbcInput) : Tendsto gap alongPowers atTop := by
  apply tendsto_atTop.2
  intro M
  have he := lower_eventually input (r:=1/12) (by norm_num)
  rw [alongPowers, eventually_inf_principal] at he ⊢
  filter_upwards [he,big_logs (12 * Real.log (M : ℝ))] with x h hl hx
  have ht := h hx
  rw [score, le_div_iff₀ (log_pos_of_power hx)] at ht
  by_contra! hM
  have hlt := Real.log_lt_log (by exact_mod_cast gap_pos x : 0 < (gap x : ℝ))
    (by exact_mod_cast hM : (gap x : ℝ) < M)
  linarith

end PerfectPowerGaps
