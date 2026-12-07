import Mathlib

/-! The finite prime-divisor second moment used in Proposition 2 of the note. -/
set_option autoImplicit false
noncomputable section
open Finset

namespace C72a

def divisorIndicator (p n : ℕ) : ℝ := if p ∣ n then 1 else 0
def primeCount (P : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ P, divisorIndicator p n
def primeReciprocalSum (P : Finset ℕ) : ℝ := ∑ p ∈ P, (p : ℝ)⁻¹

private lemma count_multiples (X p : ℕ) :
    ∑ n ∈ Ioc 0 X, divisorIndicator p n = ((X / p : ℕ) : ℝ) := by
  simp [divisorIndicator, sum_boole, Nat.Ioc_filter_dvd_card_eq_div]

private lemma mean_lower (X : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (X : ℝ) * primeReciprocalSum P - P.card ≤ ∑ n ∈ Ioc 0 X, primeCount P n := by
  simp only [primeCount, primeReciprocalSum, mul_sum]
  rw [sum_comm]
  simp_rw [count_multiples]
  have hh : ∀ p ∈ P, (X : ℝ) * (p : ℝ)⁻¹ - 1 ≤ ((X/p : ℕ) : ℝ) := by
    intro p hmem
    have hpos : 0 < (p : ℝ) := by exact_mod_cast (hp p hmem).pos
    have hlt : X < (X/p+1)*p := by
      have := Nat.mod_lt X (hp p hmem).pos
      have := Nat.mod_add_div X p
      nlinarith [Nat.mul_comm p (X/p)]
    have hr : (X : ℝ) < (((X/p : ℕ) : ℝ)+1)*p := by exact_mod_cast hlt
    have hh := (div_lt_iff₀ hpos).2 hr
    rw [← div_eq_mul_inv]
    linarith
  simpa [sum_sub_distrib] using sum_le_sum hh

private lemma mixed_count (X p r : ℕ) (hp : p.Prime) (hr : r.Prime) :
    ∑ n ∈ Ioc 0 X, divisorIndicator p n * divisorIndicator r n ≤
    (X : ℝ) * (p : ℝ)⁻¹ * (r : ℝ)⁻¹ + (if p = r then (X : ℝ) * (p : ℝ)⁻¹ else 0) := by
  by_cases h : p = r
  · subst r
    have hdiag (n : ℕ) : divisorIndicator p n * divisorIndicator p n = divisorIndicator p n := by
      simp [divisorIndicator]
    simp_rw [hdiag, count_multiples]
    have hle : ((X / p : ℕ) : ℝ) ≤ (X : ℝ) * (p : ℝ)⁻¹ := by
      simpa [div_eq_mul_inv] using (Nat.cast_div_le (m := X) (n := p) (α := ℝ))
    simp only [ite_true]
    exact hle.trans (le_add_of_nonneg_left (by positivity))
  · have hc := (Nat.coprime_primes hp hr).2 h
    have heq (n : ℕ) :
        divisorIndicator p n * divisorIndicator r n = divisorIndicator (p*r) n := by
      have he : p*r ∣ n ↔ p ∣ n ∧ r ∣ n := ⟨fun hn =>
        ⟨(dvd_mul_right p r).trans hn, (dvd_mul_left r p).trans hn⟩,
        fun hh => Nat.Coprime.mul_dvd_of_dvd_of_dvd hc hh.1 hh.2⟩
      simp only [divisorIndicator, he]; split_ifs <;> simp_all
    simp_rw [heq, count_multiples]
    simpa [h, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      (Nat.cast_div_le (m := X) (n := p*r) (α := ℝ))

theorem prime_variance (X : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    ∑ n ∈ Ioc 0 X, (primeCount P n - primeReciprocalSum P)^2 ≤
      X * primeReciprocalSum P + 2 * primeReciprocalSum P * P.card := by
  let H := primeReciprocalSum P
  have hH : 0 ≤ H := by dsimp [H, primeReciprocalSum]; positivity
  have sec : ∑ n ∈ Ioc 0 X, (primeCount P n)^2 ≤ (X : ℝ) * H^2 + X*H := by
    calc
      _ = ∑ p ∈ P, ∑ r ∈ P, ∑ n ∈ Ioc 0 X, divisorIndicator p n * divisorIndicator r n := by
        simp only [primeCount, pow_two, sum_mul_sum]
        rw [sum_comm]
        exact sum_congr rfl (fun _ _ => sum_comm)
      _ ≤ ∑ p ∈ P, ∑ r ∈ P, ((X : ℝ) * (p : ℝ)⁻¹ * (r : ℝ)⁻¹ +
            if p = r then (X : ℝ) * (p : ℝ)⁻¹ else 0) :=
        sum_le_sum fun p hp' => sum_le_sum fun r hr' => mixed_count X p r (hp _ hp') (hp _ hr')
      _ = _ := by
        simp only [sum_add_distrib, ← mul_sum]
        simp [H, primeReciprocalSum, ← sum_mul, ← mul_sum, mul_assoc, pow_two]
  have low := mul_le_mul_of_nonneg_left (mean_lower X P hp) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hH)
  change (∑ n ∈ Ioc 0 X, (primeCount P n - H)^2) ≤ X * H + 2 * H * P.card
  calc
    _ = (∑ n ∈ Ioc 0 X, (primeCount P n)^2) - 2*H*(∑ n ∈ Ioc 0 X, primeCount P n) + X*H^2 := by
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib]
      simp [← sum_mul, mul_comm, mul_left_comm]
    _ ≤ _ := by change 2*H*((X : ℝ)*H - P.card) ≤ _ at low; linarith

/-- Replacing the mean prime count by the actual count in a bounded complex sum. -/
theorem prime_replacement (X : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (a : ℕ → ℂ) (ha : ∀ n ∈ Ioc 0 X, ‖a n‖ ≤ 1) :
    ‖(primeReciprocalSum P : ℂ) * (∑ n ∈ Ioc 0 X, a n) -
      ∑ n ∈ Ioc 0 X, (primeCount P n : ℂ) * a n‖ ≤
    Real.sqrt X * Real.sqrt (X * primeReciprocalSum P + 2 * primeReciprocalSum P * P.card) := by
  let Δ (n : ℕ) : ℝ := primeReciprocalSum P - primeCount P n
  have he : (primeReciprocalSum P : ℂ) * (∑ n ∈ Ioc 0 X, a n) -
      ∑ n ∈ Ioc 0 X, (primeCount P n : ℂ) * a n =
      ∑ n ∈ Ioc 0 X, (Δ n : ℂ) * a n := by
    simp [Δ, sub_mul, mul_sum, sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ n ∈ Ioc 0 X, ‖(Δ n : ℂ) * a n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Ioc 0 X, |Δ n| := sum_le_sum fun n hn => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      simpa using mul_le_mul_of_nonneg_left (ha n hn) (abs_nonneg (Δ n))
    _ ≤ Real.sqrt X * Real.sqrt (∑ n ∈ Ioc 0 X, (primeCount P n - primeReciprocalSum P)^2) := by
      simpa [Δ, sq_abs, sub_sq_comm (primeReciprocalSum P)] using
        Real.sum_mul_le_sqrt_mul_sqrt (Ioc 0 X) (fun _ => (1 : ℝ)) (fun n => |Δ n|)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (prime_variance X P hp))
      (Real.sqrt_nonneg _)

end C72a
