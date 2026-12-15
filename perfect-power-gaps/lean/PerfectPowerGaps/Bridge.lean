module

public import PerfectPowerGaps.Reduction

/-!
# Return from the integer abc estimate to real exponents

The interface below uses only Init. The archive proves it by clearing the
denominator of 1 + 1/(n+1). All real powers in the gap proof are then formed
in the current Mathlib.
-/

@[expose] public section

namespace PerfectPowerGaps

def IntegerAbcBound : Prop :=
  ∀ n : ℕ, ∃ K : ℕ, ∀ u v w d : ℕ, 0 < u → 0 < v → u.gcd v = 1 →
    u + v = w → 0 < d → (∃ m : ℕ, u*v*w ∣ d^m) →
    w^(n+1) ≤ K^(n+1)*d^(n+2)

theorem abc_input_of_integers (input : IntegerAbcBound) : AbcInput := by
  intro n
  obtain ⟨K,hK⟩ := input n
  refine ⟨max 1 (K : ℝ), le_max_left _ _, ?_⟩
  intro u v w hu hv hc he
  have hw : 0 < w := by omega
  have hpos : u*v*w ≠ 0 := by positivity
  let d := rad (u*v*w)
  have hd : 0 < d := rad_pos (by positivity)
  have h := hK u v w d hu hv hc he hd ⟨_, Nat.dvd_prod_primeFactors_pow_self hpos⟩
  let α := 1 + 1 / ((n : ℝ) + 1)
  have ha : α * ((n+1 : ℕ) : ℝ) = ((n+2 : ℕ) : ℝ) := by
    unfold α
    push_cast
    rw [add_mul, one_mul, one_div, inv_mul_cancel₀ (by positivity)]
    ring
  have hp : (w : ℝ)^(n+1) ≤ ((K : ℝ) * (d : ℝ)^α)^(n+1) := by
    rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg d), ha, Real.rpow_natCast]
    exact_mod_cast h
  have hb : (w : ℝ) ≤ (K : ℝ) * (d : ℝ)^α := by
    by_contra! lt
    exact (pow_lt_pow_left₀ lt (by positivity) (by omega : n+1 ≠ 0)).not_ge hp
  exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end PerfectPowerGaps
