module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Gaps between consecutive perfect powers

We count distinct values above one. At each perfect power x, the successor is
the least perfect power strictly larger than x, even if x has several presentations.
-/

@[expose] public section

open Filter
open scoped Filter

namespace PerfectPowerGaps

/-- The positive perfect powers with base at least two. -/
def powers : Set ℕ := {x | ∃ a k : ℕ, 2 ≤ a ∧ 2 ≤ k ∧ x = a ^ k}

theorem two_le_power {x : ℕ} (hx : x ∈ powers) : 2 ≤ x := by
  obtain ⟨a, k, ha, hk, rfl⟩ := hx
  exact ha.trans (Nat.le_self_pow (by omega) a)

theorem power_above (x : ℕ) : ∃ y, x < y ∧ y ∈ powers := by
  exact ⟨(x+2)^2, by nlinarith, x+2, 2, by omega, by decide, rfl⟩

open scoped Classical in
noncomputable def nextPower (x : ℕ) : ℕ := Nat.find (power_above x)

theorem next_spec (x : ℕ) : x < nextPower x ∧ nextPower x ∈ powers := by
  classical
  exact Nat.find_spec (power_above x)

theorem next_le {x y : ℕ} (lt : x < y) (hy : y ∈ powers) : nextPower x ≤ y := by
  classical
  exact Nat.find_min' (power_above x) ⟨lt, hy⟩

noncomputable def gap (x : ℕ) : ℕ := nextPower x - x

theorem gap_pos (x : ℕ) : 0 < gap x := Nat.sub_pos_of_lt (next_spec x).1

noncomputable def score (x : ℕ) : ℝ :=
  Real.log (gap x : ℝ) / Real.log (x : ℝ)

def alongPowers : Filter ℕ := atTop ⊓ 𝓟 powers

/-- The lower limit of log(gap)/log(x) through distinct perfect powers. -/
noncomputable def exponent : ℝ := liminf score alongPowers

theorem log_pos_of_power {x : ℕ} (hx : x ∈ powers) : 0 < Real.log (x : ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1 < x from two_le_power hx))

theorem log_gap_nonneg (x : ℕ) : 0 ≤ Real.log (gap x : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (show 1 ≤ gap x from gap_pos x))

theorem score_nonneg {x : ℕ} (hx : x ∈ powers) : 0 ≤ score x :=
  div_nonneg (log_gap_nonneg x) (log_pos_of_power hx).le

theorem big_logs (b : ℝ) : ∀ᶠ x : ℕ in atTop, b ≤ Real.log (x : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop b)

end PerfectPowerGaps
