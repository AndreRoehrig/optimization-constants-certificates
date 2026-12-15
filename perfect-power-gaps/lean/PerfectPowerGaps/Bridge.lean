import PerfectPowerGaps.Reduction
import Statements.AbcInequalityRationals

/-!
# The precise rational abc statement in the source archive

Only the definition of the published statement is imported in this module.
The proof of that statement is imported at the root.
-/

namespace PerfectPowerGaps

noncomputable def abcConstant (n : ℕ) : ℝ :=
  max 1 (AbcInequalityRationals.AbcStatement.tower 3 (12*n+90) : ℕ)

theorem abc_at (input : AbcInequalityRationals.Statement) (n : ℕ) :
    AbcAt (1 / ((n : ℝ) + 1)) (abcConstant n) := by
  have h : AbcInequalityRationals.AbcStatement.AbcInequality := input
  intro u v w hu hv hc he
  let K : ℝ := (AbcInequalityRationals.AbcStatement.tower 3 (12*n+90) : ℕ)
  have t : (w : ℝ) ≤ K * (rad (u*v*w) : ℝ) ^ (1 + 1 / ((n:ℝ)+1)) := h n u v w hu hv hc he
  exact t.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem abc_input_of (input : AbcInequalityRationals.Statement) : AbcInput :=
  fun n => ⟨abcConstant n, le_max_left _ _, abc_at input n⟩

end PerfectPowerGaps
