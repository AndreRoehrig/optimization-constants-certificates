import Statements.AbcInequalityRationalsProved

/-!
# An integer interface to the archived rational abc theorem

The public statement uses only natural numbers. Requiring u*v*w to divide a
power of d says that every prime of u*v*w occurs in d. The receiving project
can therefore instantiate d with its own definition of the radical.
-/

open AbcInequalityRationals.AbcStatement

theorem integerABC :
    ∀ n : ℕ, ∃ K : ℕ, ∀ u v w d : ℕ, 0 < u → 0 < v → u.gcd v = 1 →
      u + v = w → 0 < d → (∃ m : ℕ, u*v*w ∣ d^m) →
      w^(n+1) ≤ K^(n+1)*d^(n+2) := by
  have h : AbcInequality := w072955.w765667
  intro n
  let K := tower 3 (12*n+90)
  refine ⟨K, ?_⟩
  intro u v w d hu hv hc he hd hdiv
  have hw : 0 < w := by omega
  have hpos : u*v*w ≠ 0 := by positivity
  have sub := (Nat.exists_dvd_pow_iff hpos hd.ne').mp hdiv
  have hr : naturalRadical (u*v*w) ≤ d :=
    Nat.le_of_dvd hd ((Nat.prod_primeFactors_dvd_iff hd.ne').mpr sub)
  have e := h n u v w hu hv hc he
  let α := 1 + 1 / ((n : ℝ) + 1)
  have hle : (w : ℝ) ≤ (K : ℝ) * (d : ℝ) ^ α := by
    refine e.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hr)
      (by positivity)
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg w) hle (n+1)
  have ha : α * ((n+1 : ℕ) : ℝ) = ((n+2 : ℕ) : ℝ) := by
    unfold α
    push_cast
    rw [add_mul, one_mul, one_div, inv_mul_cancel₀ (by positivity)]
    ring
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg d), ha, Real.rpow_natCast] at hp
  exact_mod_cast hp

#print axioms integerABC
