/- Modified 2026 by André Röhrig for the 219-position construction. See NOTICE. -/
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/- Modified 2026: exponents retuned for the ray-partner pair-collision bound; see NOTICE. -/
import Submission.GiraudinScales
import Submission.Interpolation

namespace Heilbronn.Giraudin

open Heilbronn.Interpolation

variable {γ : ℝ}

noncomputable section
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000

/-- Polynomial bookkeeping for the shrunken lift box: with `B = r b` and
`h = r B^218`, the cube volume `r^12 B^654 h^18` divided by the cutoff
scale `B^218` is exactly `r^30 B^4360`. -/
theorem main_modulus_volume_exponent_identity (r b : ℕ) :
    let B : ℝ := (r : ℝ) * b
    let h : ℝ := giraudinMainModulus r b
    (r : ℝ)^12 * B^654 * h^18 = ((r : ℝ)^30 * B^4360) * B^218 := by
  dsimp
  have hmod : (giraudinMainModulus r b : ℝ) =
      (r : ℝ) * ((r : ℝ) * b)^218 := by simp [giraudinMainModulus]
  rw [hmod]
  ring

/-- The lift box is `r^4 B^218 q` with `B = r b`. -/
theorem liftBoxSize_real_eq (r b q : ℕ) :
    (liftBoxSize r b q : ℝ) = (r : ℝ)^4 * ((r : ℝ) * b)^218 * q := by
  simp only [liftBoxSize, liftMultiplicity, giraudinMainModulus, Nat.cast_mul, Nat.cast_pow]
  ring

/-- Bertrand's first-prime interval gives the exact sixth-power scale for
`r*b`; this is the parameter form consumed by the volume identity. -/
theorem giraudin_r_times_b_sixth_power_bounds {r b : ℕ}
    (hlo : giraudinPrimeSearchBound r < b)
    (hhi : b ≤ 2 * giraudinPrimeSearchBound r) :
    (giraudinPrimeConstant : ℝ) * (r : ℝ)^6 ≤ (r : ℝ) * b ∧
      (r : ℝ) * b ≤ (2 * (giraudinPrimeConstant : ℝ)) * (r : ℝ)^6 := by
  have hlo' : giraudinPrimeConstant * r^5 < b := by
    rw [giraudinPrimeSearchBound_eq] at hlo
    exact hlo
  have hhi' : b ≤ 2 * giraudinPrimeConstant * r^5 := by
    rw [giraudinPrimeSearchBound_eq] at hhi
    nlinarith
  have hloR : (giraudinPrimeConstant : ℝ) * (r : ℝ)^5 ≤ b := by exact_mod_cast hlo'.le
  have hhiR : (b : ℝ) ≤ 2 * (giraudinPrimeConstant : ℝ) * (r : ℝ)^5 := by exact_mod_cast hhi'
  constructor
  · calc
      (giraudinPrimeConstant : ℝ) * (r : ℝ)^6 =
          ((giraudinPrimeConstant : ℝ) * (r : ℝ)^5) * (r : ℝ) := by rw [pow_succ]; ring
      _ ≤ (b : ℝ) * r := mul_le_mul_of_nonneg_right hloR (by positivity)
      _ = (r : ℝ) * b := by ring
  · calc
      (r : ℝ) * b ≤ r * (2 * (giraudinPrimeConstant : ℝ) * (r : ℝ)^5) := by gcongr
      _ = 2 * (giraudinPrimeConstant : ℝ) * (r : ℝ)^6 := by ring

/-- The auxiliary-prime intervals and integer cutoff rounding give uniform
bounds for the volume divided by the cutoff, before converting powers of `r*b`
into powers of `r`. -/
theorem volume_cutoff_ratio_bounds {r b q : ℕ} (hr : 2 ≤ r) (hb : 1 ≤ b)
    (hqlo : giraudinMainModulus r b ^ 6 ≤ q)
    (hqhi : q ≤ 2 * giraudinMainModulus r b ^ 6) :
    (r : ℝ)^30 * ((r : ℝ) * b)^4360 ≤
        (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) ∧
      (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) ≤
        24 * ((r : ℝ)^30 * ((r : ℝ) * b)^4360) := by
  let B : ℝ := (r : ℝ) * b
  let h : ℝ := giraudinMainModulus r b
  let M : ℝ := (r : ℝ)^12 * B^654
  let V : ℝ := (r : ℝ)^30 * B^4360
  have hcut := cutoff_bounds hr hb
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hBpos : 0 < B := by
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    exact mul_pos hr0 hb0
  have hB218pos : 0 < B^218 := pow_pos hBpos _
  have hτge : B^218 / 3 ≤ (cutoff r b : ℝ) := hcut.1
  have hτhalf : (cutoff r b : ℝ) ≤ B^218 / 2 := hcut.2
  have hτpos : 0 < (cutoff r b : ℝ) := by
    have h3 : 0 < B^218 / 3 := by linarith
    exact lt_of_lt_of_le h3 hτge
  have hMpos : 0 < M := mul_pos (pow_pos hr0 _) (pow_pos hBpos _)
  have hqloR : h^6 ≤ (q : ℝ) := by
    have hh : (giraudinMainModulus r b : ℝ)^6 ≤ q := by exact_mod_cast hqlo
    simpa [h] using hh
  have hqhiR : (q : ℝ) ≤ 2 * h^6 := by
    have hh : (q : ℝ) ≤ 2 * (giraudinMainModulus r b : ℝ)^6 := by exact_mod_cast hqhi
    simpa [h] using hh
  have hq3lo : h^18 ≤ (q : ℝ)^3 := by
    calc
      h^18 = (h^6)^3 := by rw [← pow_mul]
      _ ≤ (q : ℝ)^3 := pow_le_pow_left₀ (by positivity) hqloR 3
  have hq3hi : (q : ℝ)^3 ≤ 8 * h^18 := by
    calc
      (q : ℝ)^3 ≤ (2 * h^6)^3 := pow_le_pow_left₀ (by positivity) hqhiR 3
      _ = 8 * h^18 := by ring
  have hN3 : (liftBoxSize r b q : ℝ)^3 = M * (q : ℝ)^3 := by
    rw [liftBoxSize_real_eq]
    dsimp [M, B]
    ring
  have hid : M * h^18 = V * B^218 := by
    have hh := main_modulus_volume_exponent_identity r b
    dsimp only at hh
    dsimp only [M, V, B, h]
    linear_combination hh
  have hVpos : 0 < V := mul_pos (pow_pos hr0 _) (pow_pos hBpos _)
  have hτle : (cutoff r b : ℝ) ≤ B^218 := by linarith
  have hlow : V ≤ M * (q : ℝ)^3 / (cutoff r b : ℝ) := by
    rw [le_div_iff₀ hτpos]
    calc
      V * (cutoff r b : ℝ) ≤ V * B^218 := mul_le_mul_of_nonneg_left hτle hVpos.le
      _ = M * h^18 := hid.symm
      _ ≤ M * (q : ℝ)^3 := mul_le_mul_of_nonneg_left hq3lo hMpos.le
  have hupp : M * (q : ℝ)^3 / (cutoff r b : ℝ) ≤ 24 * V := by
    rw [div_le_iff₀ hτpos]
    calc
      M * (q : ℝ)^3 ≤ M * (8 * h^18) := mul_le_mul_of_nonneg_left hq3hi hMpos.le
      _ = 8 * (V * B^218) := by rw [← hid]; ring
      _ = 24 * V * (B^218 / 3) := by ring
      _ ≤ 24 * V * (cutoff r b : ℝ) :=
        mul_le_mul_of_nonneg_left hτge (by linarith)
  rw [hN3]
  exact ⟨hlow, hupp⟩

/-- Generic exponent shift used to eliminate `r*b` in favor of `r`. -/
theorem r_pow_volume_shift (x r : ℝ) :
    (r^30 * (x * r^6)^4360) = x^4360 * r^26190 := by
  ring

/-- The full two-sided volume/cutoff estimate, with all three prime
parameters eliminated in favor of the source prime `r`. -/
theorem giraudin_volume_cutoff_prime_power_bounds {r b q : ℕ}
    (hr : 2 ≤ r) (hb : 1 ≤ b)
    (hbl : giraudinPrimeSearchBound r < b)
    (hbu : b ≤ 2 * giraudinPrimeSearchBound r)
    (hqlo : giraudinMainModulus r b ^ 6 ≤ q)
    (hqhi : q ≤ 2 * giraudinMainModulus r b ^ 6) :
    (giraudinPrimeConstant : ℝ)^4360 * (r : ℝ)^26190 ≤
        (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) ∧
      (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) ≤
        (24 * (2 * (giraudinPrimeConstant : ℝ))^4360) *
          (r : ℝ)^26190 := by
  have hratio := volume_cutoff_ratio_bounds hr hb hqlo hqhi
  have hB := giraudin_r_times_b_sixth_power_bounds hbl hbu
  have hpowlo := pow_le_pow_left₀ (by positivity) hB.1 4360
  have hpowhi := pow_le_pow_left₀ (by positivity) hB.2 4360
  have hr42 : (0 : ℝ) ≤ (r : ℝ)^30 := by positivity
  constructor
  · calc
      (giraudinPrimeConstant : ℝ)^4360 * (r : ℝ)^26190 =
          (r : ℝ)^30 * ((giraudinPrimeConstant : ℝ) * (r : ℝ)^6)^4360 :=
        (r_pow_volume_shift _ _).symm
      _ ≤ (r : ℝ)^30 * ((r : ℝ) * b)^4360 :=
        mul_le_mul_of_nonneg_left hpowlo hr42
      _ ≤ (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) := hratio.1
  · calc
      (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) ≤
          24 * ((r : ℝ)^30 * ((r : ℝ) * b)^4360) := hratio.2
      _ ≤ 24 * ((r : ℝ)^30 *
          ((2 * (giraudinPrimeConstant : ℝ)) * (r : ℝ)^6)^4360) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpowhi hr42) (by norm_num)
      _ = (24 * (2 * (giraudinPrimeConstant : ℝ))^4360) *
          (r : ℝ)^26190 := by
        rw [r_pow_volume_shift, mul_assoc]

/-- The exact volume bounds imply constant-factor bounds for the real
sampling scale at the interpolation exponent. -/
theorem realSampleSize_fixed_factor_bounds {r b q : ℕ}
    (hr : 5 ≤ r) (hb : 1 ≤ b)
    (hbl : giraudinPrimeSearchBound r < b)
    (hbu : b ≤ 2 * giraudinPrimeSearchBound r)
    (hqlo : giraudinMainModulus r b ^ 6 ≤ q)
    (hqhi : q ≤ 2 * giraudinMainModulus r b ^ 6) :
    (giraudinPrimeConstant : ℝ)^2180 * (r : ℝ)^(giraudinAlpha γ) ≤
        realSampleSize γ r b q ∧
      realSampleSize γ r b q ≤
        Real.sqrt (24 * (2 * (giraudinPrimeConstant : ℝ))^4360) *
          (r : ℝ)^(giraudinAlpha γ) := by
  have hX := giraudin_volume_cutoff_prime_power_bounds (by omega) hb hbl hbu hqlo hqhi
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have halpha : (r : ℝ)^(giraudinAlpha γ) =
      (r : ℝ)^γ * (r : ℝ)^(13095 : ℝ) := by
    rw [giraudinAlpha_eq, Real.rpow_add hrpos]
  have hpow : (r : ℝ)^(26190 : ℝ) = ((r : ℝ)^(13095 : ℝ))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]
    norm_num
  have hpow' : (r : ℝ)^26190 = (r : ℝ)^(26190 : ℝ) := by norm_num
  have hCpos : 0 < (giraudinPrimeConstant : ℝ) := by norm_num [giraudinPrimeConstant]
  have hCpow : ((giraudinPrimeConstant : ℝ)^2180)^2 ≤
      (giraudinPrimeConstant : ℝ)^4360 := by
    rw [← pow_mul]
  have hlowroot : (giraudinPrimeConstant : ℝ)^2180 * (r : ℝ)^(13095 : ℝ) ≤
      Real.sqrt ((liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, ← hpow, ← hpow']
    calc
      ((giraudinPrimeConstant : ℝ)^2180)^2 * (r : ℝ)^26190 ≤
          (giraudinPrimeConstant : ℝ)^4360 * (r : ℝ)^26190 :=
        mul_le_mul_of_nonneg_right hCpow (by positivity)
      _ ≤ _ := hX.1
  let K : ℝ := 24 * (2 * (giraudinPrimeConstant : ℝ))^4360
  have hK : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (by norm_num) (pow_nonneg (mul_nonneg (by norm_num) hCpos.le) _)
  have hupproot : Real.sqrt ((liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ)) ≤
      Real.sqrt K * (r : ℝ)^(13095 : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor
    · exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (r : ℝ)) _)
    · rw [mul_pow, Real.sq_sqrt hK]
      rw [← hpow, ← hpow']
      exact hX.2
  unfold realSampleSize
  constructor
  · rw [halpha]
    calc
      (giraudinPrimeConstant : ℝ)^2180 *
          ((r : ℝ)^γ * (r : ℝ)^(13095 : ℝ)) =
          (r : ℝ)^γ *
            ((giraudinPrimeConstant : ℝ)^2180 * (r : ℝ)^(13095 : ℝ)) := by ring
      _ ≤ (r : ℝ)^γ *
          Real.sqrt ((liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ)) :=
        mul_le_mul_of_nonneg_left hlowroot
          (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ r) γ)
  · calc
      (r : ℝ)^γ *
          Real.sqrt ((liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ)) ≤
          (r : ℝ)^γ * (Real.sqrt K * (r : ℝ)^(13095 : ℝ)) :=
        mul_le_mul_of_nonneg_left hupproot
          (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ r) γ)
      _ = Real.sqrt K *
          ((r : ℝ)^γ * (r : ℝ)^(13095 : ℝ)) := by ring
      _ = Real.sqrt K * (r : ℝ)^(giraudinAlpha γ) := by rw [← halpha]

/-- Flooring preserves fixed-factor growth once the real scale exceeds two. -/
theorem sampleCount_fixed_factor_bounds {r b q : ℕ}
    (hr : 5 ≤ r) (hb : 1 ≤ b)
    (hbl : giraudinPrimeSearchBound r < b)
    (hbu : b ≤ 2 * giraudinPrimeSearchBound r)
    (hqlo : giraudinMainModulus r b ^ 6 ≤ q)
    (hqhi : q ≤ 2 * giraudinMainModulus r b ^ 6)
    (hlarge : 2 ≤ realSampleSize γ r b q) :
    ((giraudinPrimeConstant : ℝ)^2180 / 2) * (r : ℝ)^(giraudinAlpha γ) ≤
        (sampleCount γ r b q : ℝ) ∧
      (sampleCount γ r b q : ℝ) ≤
        Real.sqrt (24 * (2 * (giraudinPrimeConstant : ℝ))^4360) *
          (r : ℝ)^(giraudinAlpha γ) := by
  have hreal := realSampleSize_fixed_factor_bounds (γ := γ) hr hb hbl hbu hqlo hqhi
  have hfloor := sampleCount_floor_bounds (γ := γ) (r := r) (b := b) (q := q) (by omega) hb
  have hhalf := sampleCount_half_lower (r := r) (b := b) (by omega) hb hlarge
  constructor
  · calc
      ((giraudinPrimeConstant : ℝ)^2180 / 2) * (r : ℝ)^(giraudinAlpha γ) ≤
          realSampleSize γ r b q / 2 := by nlinarith [hreal.1]
      _ ≤ (sampleCount γ r b q : ℝ) := hhalf
  · exact le_trans hfloor.1 hreal.2

/-- The constant in the exact volume lower bound is already enough to make
the real sample scale at least two throughout the admissible parameter range. -/
theorem realSampleSize_ge_two {r b q : ℕ} (hγ : 0 ≤ γ)
    (hr : 5 ≤ r) (hb : 1 ≤ b)
    (hbl : giraudinPrimeSearchBound r < b)
    (hbu : b ≤ 2 * giraudinPrimeSearchBound r)
    (hqlo : giraudinMainModulus r b ^ 6 ≤ q)
    (hqhi : q ≤ 2 * giraudinMainModulus r b ^ 6) :
    2 ≤ realSampleSize γ r b q := by
  have hX := giraudin_volume_cutoff_prime_power_bounds (by omega) hb hbl hbu hqlo hqhi
  have hpc : (4 : ℝ) ≤ giraudinPrimeConstant := by
    norm_num [giraudinPrimeConstant]
  have hCpow' : (giraudinPrimeConstant : ℝ) ≤
      (giraudinPrimeConstant : ℝ)^4360 :=
    le_self_pow₀ (by linarith) (by norm_num : 4360 ≠ 0)
  have hCpow : (4 : ℝ) ≤ (giraudinPrimeConstant : ℝ)^4360 :=
    hpc.trans hCpow'
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hr708 : (1 : ℝ) ≤ (r : ℝ)^26190 := one_le_pow₀ hrR
  have hvol : 4 ≤ (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) := by
    have hmul := mul_le_mul hCpow hr708 (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
    nlinarith [hX.1]
  have hgamma : 0 ≤ 2 * γ := by positivity
  have hrpow : (1 : ℝ) ≤ (r : ℝ)^(2 * γ) := Real.one_le_rpow hrR hgamma
  have hsq := realSampleSize_sq_rpow (γ := γ) (r := r) (b := b) (q := q) (by omega) hb
  have hsq4 : 4 ≤ realSampleSize γ r b q ^ 2 := by
    rw [hsq]
    calc
      4 = 1 * 4 := by ring
      _ ≤ (r : ℝ)^(2 * γ) *
          ((liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ)) :=
        mul_le_mul hrpow hvol (by norm_num) (by positivity)
      _ = (r : ℝ)^(2 * γ) *
          (liftBoxSize r b q : ℝ)^3 / (cutoff r b : ℝ) := by ring
  have hnonneg : 0 ≤ realSampleSize γ r b q := by
    unfold realSampleSize
    positivity
  nlinarith

#print axioms main_modulus_volume_exponent_identity
#print axioms giraudin_r_times_b_sixth_power_bounds
#print axioms volume_cutoff_ratio_bounds
#print axioms giraudin_volume_cutoff_prime_power_bounds
#print axioms realSampleSize_fixed_factor_bounds

end
end Heilbronn.Giraudin
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
