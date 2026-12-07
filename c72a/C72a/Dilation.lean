import C72a.PrimeVariance

/-! An explicit finite form of the prime-dilation argument for bounded complex sequences. -/
set_option autoImplicit false
noncomputable section
open Finset

namespace C72a

private lemma sum_multiples {p : ℕ} (hp : 0 < p) (X : ℕ) (a : ℕ → ℂ) :
    ∑ n ∈ Ioc 0 X, (divisorIndicator p n : ℂ) * a n =
      ∑ m ∈ Ioc 0 (X/p), a (m*p) := by
  simp only [divisorIndicator, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
    ite_mul, one_mul, zero_mul, ← sum_filter]
  apply sum_nbij' (fun n => n/p) (fun m => m*p)
  · intro n hn
    obtain ⟨hn, hd⟩ := mem_filter.mp hn
    obtain ⟨hn0, hnX⟩ := mem_Ioc.mp hn
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn0 hd) hp, Nat.div_le_div_right hnX⟩
  · intro m hm
    obtain ⟨hm0, hmX⟩ := mem_Ioc.mp hm
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hm0 hp, (Nat.le_div_iff_mul_le hp).mp hmX⟩,
      dvd_mul_left p m⟩
  · intro n hn
    exact Nat.div_mul_cancel (mem_filter.mp hn).2
  · exact fun m _ => Nat.mul_div_cancel m hp
  · intro n hn
    rw [Nat.div_mul_cancel (mem_filter.mp hn).2]

def dilate (X : ℕ) (g : ℕ → ℂ) (m p : ℕ) : ℂ :=
  if m ≤ X/p then g (m*p) else 0

private lemma div_le_half {p : ℕ} (hp : p.Prime) (X : ℕ) : X/p ≤ X/2 :=
  Nat.div_le_div_left hp.two_le (by decide)

private lemma cut_prefix {u T : ℕ} (hu : u ≤ T) (a : ℕ → ℂ) :
    ∑ m ∈ Ioc 0 T, (if m ≤ u then a m else 0) = ∑ m ∈ Ioc 0 u, a m := by
  rw [← sum_filter]
  have h : (Ioc 0 T).filter (· ≤ u) = Ioc 0 u := by ext; simp; omega
  rw [h]

private lemma weighted_dilations (X : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (f : ℕ →* ℂ) (g : ℕ → ℂ) :
    ∑ n ∈ Ioc 0 X, (primeCount P n : ℂ) * (f n * g n) =
    ∑ m ∈ Ioc 0 (X/2), f m * ∑ p ∈ P, f p * dilate X g m p := by
  simp only [primeCount, Complex.ofReal_sum, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := Ioc 0 (X/2))]
  refine sum_congr rfl fun p hmem => ?_
  rw [sum_multiples (hp p hmem).pos]
  simp only [dilate, mul_ite, mul_zero, map_mul]
  rw [cut_prefix (div_le_half (hp p hmem) X)]
  exact sum_congr rfl fun _ _ => by ring

/-- The correlation of the p- and r-dilations is summed over their actual common prefix. -/
def correlation (X : ℕ) (g : ℕ → ℂ) (p r : ℕ) : ℂ :=
  ∑ m ∈ Ioc 0 (min (X/p) (X/r)), g (m*p) * (starRingEnd ℂ) (g (m*r))

private lemma correlation_identity {p r : ℕ} (hp : p.Prime) (X : ℕ) (g : ℕ → ℂ) :
    ∑ m ∈ Ioc 0 (X/2), dilate X g m p * (starRingEnd ℂ) (dilate X g m r) =
      correlation X g p r := by
  have h (m : ℕ) : dilate X g m p * (starRingEnd ℂ) (dilate X g m r) =
      if m ≤ min (X/p) (X/r) then g (m*p) * (starRingEnd ℂ) (g (m*r)) else 0 := by
    unfold dilate
    split_ifs <;> simp_all <;> omega
  simp_rw [h]
  exact cut_prefix ((min_le_left _ _).trans (div_le_half hp X)) _

private lemma diagonal (X p : ℕ) (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) :
    ‖correlation X g p p‖ ≤ (X : ℝ) * (p : ℝ)⁻¹ := by
  unfold correlation
  rw [min_self]
  calc
    _ ≤ ∑ m ∈ Ioc 0 (X/p), ‖g (m*p) * (starRingEnd ℂ) (g (m*p))‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Ioc 0 (X/p), (1 : ℝ) := sum_le_sum fun n _ => by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hg _)).trans (hg _)
    _ = ((X/p : ℕ) : ℝ) := by simp
    _ ≤ _ := by simpa [div_eq_mul_inv] using (Nat.cast_div_le (m := X) (n := p) (α := ℝ))

private lemma column_energy (I P : Finset ℕ) (a : ℕ → ℕ → ℂ) :
    ∑ m ∈ I, ‖∑ p ∈ P, a m p‖^2 ≤
      ∑ p ∈ P, ∑ r ∈ P, ‖∑ m ∈ I, a m p * (starRingEnd ℂ) (a m r)‖ := by
  have h (m : ℕ) : ‖∑ p ∈ P, a m p‖^2 =
      (∑ p ∈ P, ∑ r ∈ P, a m p * (starRingEnd ℂ) (a m r)).re := by
    rw [← sum_mul_sum, ← map_sum, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [h]
  rw [← Complex.re_sum, sum_comm]
  apply (Complex.re_le_norm _).trans
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
  rw [sum_comm]
  exact norm_sum_le _ _

/-- Only the off-diagonal correlations of the test sequence are inputs. -/
theorem finite_dilation (X : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (f : ℕ →* ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1)
    (D : ℝ) (hD : ∀ p ∈ P, ∀ r ∈ P, p ≠ r → ‖correlation X g p r‖ ≤ D) :
    primeReciprocalSum P * ‖∑ n ∈ Ioc 0 X, f n * g n‖ ≤
    Real.sqrt X * Real.sqrt (X * primeReciprocalSum P + 2 * primeReciprocalSum P * P.card) +
    Real.sqrt (X/2 : ℕ) * Real.sqrt (X * primeReciprocalSum P + P.card * (P.card - 1 : ℕ) * D) := by
  let Z (m : ℕ) := ∑ p ∈ P, f p * dilate X g m p
  have fg (n : ℕ) : ‖f n * g n‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hg _)
  have hcols (p : ℕ) (hp' : p ∈ P) (r : ℕ) (hr' : r ∈ P) :
      ‖∑ m ∈ Ioc 0 (X/2), (f p * dilate X g m p) *
        (starRingEnd ℂ) (f r * dilate X g m r)‖ ≤
      if p = r then (X : ℝ) * (p : ℝ)⁻¹ else D := by
    have hrew (m : ℕ) : (f p * dilate X g m p) * (starRingEnd ℂ) (f r * dilate X g m r) =
        (f p * (starRingEnd ℂ) (f r)) * (dilate X g m p * (starRingEnd ℂ) (dilate X g m r)) := by
      rw [map_mul]; ring
    simp_rw [hrew]
    rw [← mul_sum, correlation_identity (hp _ hp'), norm_mul]
    have hcoef : ‖f p * (starRingEnd ℂ) (f r)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hf _)
    refine (mul_le_of_le_one_left (norm_nonneg _) hcoef).trans ?_
    split <;> rename_i hpr
    · subst r; exact diagonal X p g hg
    · exact hD _ hp' _ hr' hpr
  have henergy : ∑ m ∈ Ioc 0 (X/2), ‖Z m‖^2 ≤
      X * primeReciprocalSum P + P.card * (P.card-1 : ℕ) * D := by
    apply (column_energy _ P (fun m p => f p * dilate X g m p)).trans
    refine (sum_le_sum (fun p hp' => sum_le_sum (hcols p hp'))).trans (le_of_eq ?_)
    have hrow (p : ℕ) (hp' : p ∈ P) :
        (∑ r ∈ P, if p = r then (X : ℝ) * (p : ℝ)⁻¹ else D) =
        X * (p : ℝ)⁻¹ + (P.card-1 : ℕ) * D := by
      rw [← sum_erase_add _ _ hp']
      have : (∑ r ∈ P.erase p, if p = r then (X : ℝ) * (p : ℝ)⁻¹ else D) =
          ∑ _r ∈ P.erase p, D := sum_congr rfl fun r hr => by
            simp [(ne_of_mem_erase hr).symm]
      rw [this]; simp [card_erase_of_mem hp', add_comm]
    rw [sum_congr rfl hrow]
    simp [primeReciprocalSum, sum_add_distrib, ← mul_sum, mul_assoc]
  have hT : ‖∑ m ∈ Ioc 0 (X/2), f m * Z m‖ ≤
      Real.sqrt (X/2 : ℕ) *
        Real.sqrt (X * primeReciprocalSum P + P.card * (P.card - 1 : ℕ) * D) := by
    calc
      _ ≤ ∑ m ∈ Ioc 0 (X/2), ‖f m * Z m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Ioc 0 (X/2), ‖Z m‖ := sum_le_sum fun m _ => by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hf _)
      _ ≤ Real.sqrt (X/2 : ℕ) * Real.sqrt (∑ m ∈ Ioc 0 (X/2), ‖Z m‖ ^ 2) := by
        simpa using Real.sum_mul_le_sqrt_mul_sqrt (Ioc 0 (X/2)) (fun _ => (1 : ℝ)) (fun m => ‖Z m‖)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt henergy) (Real.sqrt_nonneg _)
  have hrepl := prime_replacement X P hp (fun n => f n * g n) (fun n _ => fg n)
  rw [weighted_dilations X P hp f g] at hrepl
  have hH : 0 ≤ primeReciprocalSum P := by unfold primeReciprocalSum; positivity
  let a := (primeReciprocalSum P : ℂ) * ∑ n ∈ Ioc 0 X, f n * g n
  let b := ∑ m ∈ Ioc 0 (X/2), f m * Z m
  calc
    _ = ‖a‖ := by simp [a, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hH]
    _ = ‖(a-b)+b‖ := by rw [sub_add_cancel]
    _ ≤ ‖a-b‖ + ‖b‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hrepl hT

end C72a
