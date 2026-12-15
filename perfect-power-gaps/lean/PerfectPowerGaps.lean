import PerfectPowerGaps.Structure
import PerfectPowerGaps.Sequence
import PerfectPowerGaps.Bridge
import IntegerAbc

/-!
# Exact exponent for gaps between consecutive perfect powers

The proof of rational abc comes from Alpöge, Anonymous and Claude, project 11,
as archived by Andrew Sutherland at MIT on 12 December 2026. The archived proof is
replayed by the current Lean kernel. Only an integer statement crosses the
library boundary.
-/

open Filter

namespace PerfectPowerGaps

/-- The archived gcd divides both inputs. Consequently it is one whenever
the current gcd is one, irrespective of the two implementations. -/
theorem integer_bound : IntegerAbcBound := by
  intro n
  obtain ⟨K, hK⟩ := Archived.integerABC n
  refine ⟨K, ?_⟩
  intro u v w d hu hv hc he hd hdiv
  have h : Archived.Nat.gcd u v ∣ Nat.gcd u v :=
    Nat.dvd_gcd (Archived.Nat.gcd_dvd_left u v) (Archived.Nat.gcd_dvd_right u v)
  rw [hc] at h
  exact hK u v w d hu hv (Nat.eq_one_of_dvd_one h) he hd hdiv

theorem abcInput : AbcInput := abc_input_of_integers integer_bound

/-- The lower limit of the logarithmic gap ratios is exactly one sixth. -/
theorem exact_exponent : exponent = 1/6 := exact_of_abc abcInput

/-- The same theorem, literally using adjacent entries of the increasing list. -/
theorem exact_sequence :
    liminf (fun n : ℕ => Real.log ((p (n+1) - p n : ℕ) : ℝ) / Real.log (p n : ℝ))
      atTop = 1/6 := sequence_exponent.trans exact_exponent

theorem pillai : Tendsto gap alongPowers atTop := pillai_of_abc abcInput

theorem small_pairs {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 3/10) :
    ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, x ∈ powers → y ∈ powers → x < y →
      Real.log ((y-x : ℕ) : ℝ) < r * Real.log (x : ℝ) →
        nextPower x = y ∧ IsSquareAndCube x y :=
  structure_of_abc abcInput hr0 hr

theorem pell_consecutive :
    ∀ᶠ z : ℕ in atTop, ∀ w : ℕ, 0 < w → z^2 + 1 = 2*w^2 →
      nextPower (pellCube z) = pellSquare z w ∧ gap (pellCube z) = 216*(2*z+11) :=
  pell_consecutive_of_abc abcInput

end PerfectPowerGaps

#print axioms PerfectPowerGaps.integer_bound
#print axioms PerfectPowerGaps.exponent_le
#print axioms PerfectPowerGaps.exact_exponent
#print axioms PerfectPowerGaps.exact_sequence
#print axioms PerfectPowerGaps.pillai
#print axioms PerfectPowerGaps.small_pairs
#print axioms PerfectPowerGaps.pell_consecutive
