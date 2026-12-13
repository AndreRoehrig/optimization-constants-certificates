/- Modified 2026 by André Röhrig for the 219-position construction. See NOTICE. -/
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/- Modified 2026: exponents retuned for the ray-partner pair-collision bound; see NOTICE. -/
import Submission.GiraudinConfiguration
import Submission.GiraudinCardinality
import Submission.Interpolation

namespace Heilbronn.Giraudin

set_option maxRecDepth 30000
set_option maxHeartbeats 1500000

open Heilbronn.Interpolation OAI.Problem355 BigOSpeedrun.HeilbronnTriangle

/-- Any nonnegative rational saving strictly below the limiting exponent
is attained by Giraudin's construction. -/
theorem giraudin_bound_of_lt (η : ℚ) (hη : 0 ≤ η) (hηlim : η < 2 / 13096) :
    Bound η := by
  have hηR : 0 ≤ (η : ℝ) := by exact_mod_cast hη
  have hlim : (η : ℝ) < 2 / 13096 := by
    have hh := (Rat.cast_lt (K := ℝ)).mpr hηlim
    simpa using hh
  have hmul : (η : ℝ) * 13096 < 2 := (lt_div_iff₀ (by norm_num)).mp hlim
  let γ : ℝ := 13095 * (η : ℝ) / (2 - (η : ℝ))
  have hden : 0 < 2 - (η : ℝ) := by linarith
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have hγ₁ : γ < 1 := by
    dsimp [γ]
    apply (div_lt_iff₀ hden).2
    linarith
  have hprod : giraudinAlpha γ * (η : ℝ) = 2 * γ := by
    rw [giraudinAlpha_eq]
    have hne : (2 : ℝ) - (η : ℝ) ≠ 0 := ne_of_gt hden
    have hγdef : γ = 13095 * (η : ℝ) / (2 - (η : ℝ)) := rfl
    rw [hγdef]
    have hgoal : (13095 * (η : ℝ) / (2 - (η : ℝ)) + 13095) * (η : ℝ) =
        2 * (13095 * (η : ℝ) / (2 - (η : ℝ))) := by
      field_simp
      ring
    linarith [hgoal]
  have hC : 0 ≤ 33 * (slabCountConstant / (21 / 64 : ℝ)^2) := by
    have hn := slabCountConstant_nonneg
    positivity
  obtain ⟨Rc, hconfig⟩ := exists_giraudin_configuration_for_large_prime hγ hγ₁ hC
  let R := max 5 Rc
  have hpc : (0 : ℝ) < giraudinPrimeConstant := by
    norm_num [giraudinPrimeConstant]
  have ha : 0 < (giraudinPrimeConstant : ℝ)^2180 / 2 := by positivity
  have hb : 0 < Real.sqrt (24 * (2 * (giraudinPrimeConstant : ℝ))^4360) := by
    apply Real.sqrt_pos.2
    positivity
  apply bound_of_giraudin_prime_configurations R
    ((giraudinPrimeConstant : ℝ)^2180 / 2)
    (Real.sqrt (24 * (2 * (giraudinPrimeConstant : ℝ))^4360)) ha hb hγ η hηR hprod
  intro r hr hprime
  have hrc : Rc ≤ r := le_trans (Nat.le_max_right 5 Rc) hr
  obtain ⟨b, q, hbprime, hqprime, hbl, hbu, hqlo, hqhi,
      P, hcard, hsquare, harea⟩ := hconfig r hrc hprime
  have hsize := sampleCount_fixed_factor_bounds (by omega) (by omega)
    hbl hbu (Nat.le_of_lt hqlo) hqhi
    (realSampleSize_ge_two hγ (by omega) (by omega) hbl hbu
      (Nat.le_of_lt hqlo) hqhi)
  refine ⟨P, ?_, ?_, hsquare, ?_⟩
  · simpa [hcard] using hsize.1
  · simpa [hcard] using hsize.2
  · simpa [hcard] using harea

theorem giraudin_bound : Bound ((1 : ℚ) / 6549) :=
  giraudin_bound_of_lt _ (by norm_num) (by norm_num)

#print axioms giraudin_bound_of_lt

end Heilbronn.Giraudin
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
