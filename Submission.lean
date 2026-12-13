/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE.
Modified 2026 to use determinant alternation and a 540-position window. See NOTICE. -/
import Submission.GiraudinFamily

/-- A concrete saving just below the limit `2/32356` of the exponent tuning. -/
theorem Race.bound :
    BigOSpeedrun.HeilbronnTriangle.Bound ((2305843009213693952 : ℚ) / 37303928203059140787811) :=
  Heilbronn.Giraudin.giraudin_bound_of_lt _ (by norm_num) (by norm_num)

/-- The submitted saving strictly improves the previously formalized saving. -/
theorem Race.saving_improves :
    (1 : ℚ) / 37779 < 2305843009213693952 / 37303928203059140787811 := by
  norm_num

#print axioms Race.bound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
