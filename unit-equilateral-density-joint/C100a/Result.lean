module

public import C100a.Banach
public import C100a.Checked

@[expose] public section

namespace C100a
open MeasureTheory

theorem periodic_bound {L : ℝ} (hL : 0 < L) {p : Pattern} (hp : p.avoids L) :
    p.density ≤ cutoff :=
  periodic_bound_of_check checked checkedRadial hL hp

/-- The same algebraic root bounds every Lebesgue-measurable set. -/
theorem joint_upper_bound {S : Set Plane} (hS : NullMeasurableSet S volume) (h : Avoids S) :
    upperBanachDensity S ≤ cutoff :=
  upper_bound checked checkedRadial hS h

theorem set_density_strict {S : Set Plane} (hS : NullMeasurableSet S volume) (h : Avoids S) :
    upperBanachDensity S < 547646912173 / 10^12 :=
  lt_of_le_of_lt (joint_upper_bound hS h) cutoff_bracket.2

/-- Supremum over all Lebesgue-measurable avoiding sets, with axis-parallel squares. -/
theorem triangle_density_le_root : triangleDensity ≤ cutoff :=
  triangle_density_le_of_check checked checkedRadial

theorem triangle_density_strict : triangleDensity < 547646912173 / 10^12 :=
  lt_of_le_of_lt triangle_density_le_root cutoff_bracket.2

end C100a
