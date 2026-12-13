/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE.
Modified 2026 by André Röhrig to use the 219-position construction. -/
import Submission.GiraudinFamily
import Submission.SavingExponent

/-- A fixed saving for every sufficiently large size. -/
theorem Race.bound :
    BigOSpeedrun.HeilbronnTriangle.Bound ((1 : ℚ) / 6549) :=
  Heilbronn.Giraudin.giraudin_bound_of_lt _ (by norm_num) (by norm_num)

/-- Comparison with the entire earlier family of rational savings. -/
theorem Race.saving_improves : (1 : ℚ) / 16178 < 1 / 6549 := by norm_num

#print axioms Race.bound
#print axioms Heilbronn.Giraudin.giraudin_bound_of_lt

/-- Bound for the real supremum used in the optimization catalogue. -/
theorem Heilbronn.savingExponent_ge : (1 : ℝ) / 6548 ≤ Heilbronn.savingExponent :=
  Heilbronn.savingExponent_ge_of_family Heilbronn.Giraudin.giraudin_bound_of_lt

#print axioms Heilbronn.savingExponent_ge
