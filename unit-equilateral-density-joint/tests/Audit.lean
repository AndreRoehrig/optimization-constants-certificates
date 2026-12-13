module
import C100a
import Mathlib.Tactic.NormNum
meta import Lean.Util.CollectAxioms
meta import Lean.PrivateName
meta import Lean.Elab.Command

open C100a MeasureTheory
open Lean

-- Check the precise statement, including the measure and square convention.
example : triangleDensity = sSup {d | ∃ S : Set (Fin 2 → ℝ),
    NullMeasurableSet S volume ∧ Avoids S ∧
    d = Filter.limsup (fun R : ℝ => ⨆ v : Fin 2 → ℝ,
        volume.real (S ∩ Set.Icc v (fun i => v i + R)) / R^2) Filter.atTop} := by
  rfl

example : triangleDensity < (547646912173 : ℝ) / 1000000000000 := by
  rw [show (1000000000000 : ℝ) = 10^12 by norm_num]
  exact triangle_density_strict

example (S : Set (Fin 2 → ℝ)) (hm : NullMeasurableSet S volume)
    (ha : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ‖point a - point b‖ = 1 ∧
        ‖point b - point c‖ = 1 ∧ ‖point c - point a‖ = 1 → False) :
    upperBanachDensity S < (547646912173 : ℝ) / 1000000000000 := by
  rw [show (1000000000000 : ℝ) = 10^12 by norm_num]
  exact set_density_strict hm ha

#check C100a.Joint.Goal.check_sound
#check C100a.Joint.Pair.check_sound
#check C100a.triangle_density_le_of_check
#check C100a.joint_upper_bound
#check C100a.set_density_strict
#check C100a.triangle_density_le_root
#check C100a.triangle_density_strict
#print axioms C100a.triangle_density_le_of_check
#print axioms C100a.triangle_density_strict

run_cmd do
  let standard := #[`propext, `Classical.choice, `Quot.sound]
  let f := mkPrivateNameCore `C100a.Checked `C100a.checked._native.native_decide.ax_1_1
  let a := mkPrivateNameCore `C100a.CheckedAxis `C100a.checkedAxis._native.native_decide.ax_1_1
  let allAx := standard ++ #[f,a]
  for decl in [``C100a.Joint.Goal.check_sound, ``C100a.Joint.Pair.check_sound,
      ``C100a.Joint.probe_sound, ``C100a.Radial.verify_sound,
      ``C100a.triangle_density_le_of_check, ``C100a.periodic_bound_of_check,
      ``C100a.cutoff_bracket] do
    let actual ← collectAxioms decl
    unless actual.all (standard.contains ·) do
      throwError "unexpected trust assumption for {decl}: {actual}"
  for (decl,expected) in [
      (``C100a.checked,standard.push f),
      (``C100a.checkedAxis,standard.push a),
      (``C100a.triangle_density_le_root,allAx),
      (``C100a.triangle_density_strict,allAx),
      (``C100a.joint_upper_bound,allAx),
      (``C100a.set_density_strict,allAx)] do
    let actual ← collectAxioms decl
    unless actual.size == expected.size && expected.all (actual.contains ·) do
      throwError "unexpected axiom set for {decl}: {actual}"
  logInfo "All thirteen trust checks passed."
