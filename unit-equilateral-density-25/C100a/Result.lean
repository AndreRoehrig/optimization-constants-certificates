module

public import C100a.Banach
public import C100a.CheckedAxis

@[expose] public section

namespace C100a

theorem periodic_bound {L : ℝ} (hL : 0 < L) {p : Pattern} (hp : p.avoids L) :
    p.density ≤ cutoff :=
  periodic_bound_of_check checked checkedAxis hL hp

/-- Specialization to the included, machine-checked certificate. -/
theorem triangle_density_le_root : triangleDensity ≤ cutoff :=
  triangle_density_le_of_check checked checkedAxis

theorem triangle_density_strict : triangleDensity < 549921200356064 / 10^15 :=
  lt_of_le_of_lt triangle_density_le_root cutoff_bracket.2

theorem triangle_density_le : triangleDensity ≤ 549923/1000000 :=
  triangle_density_strict.le.trans (by norm_num)

theorem triangle_density_lt : triangleDensity < 55/100 :=
  lt_of_le_of_lt triangle_density_le (by norm_num)

end C100a
