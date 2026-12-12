module

import C100a
meta import Lean.Util.CollectAxioms
meta import Lean.PrivateName
meta import Lean.Elab.Command

open C100a
open Lean

-- Compare the elaborated witness with today's input, even on an incremental build.
example : certificate = (Parse.decode (include_str "../C100a/certificate.txt")).getD default := by
  rfl

#check triangle_density_le_of_check
#check triangle_density_le_root
#check triangle_density_strict
#check triangle_density_le
#check triangle_density_lt
#print axioms triangle_density_le_of_check
#print axioms triangle_density_strict

-- Compare the entire transitive axiom sets with the expected lists.
run_cmd do
  let standard := #[`propext, `Classical.choice, `Quot.sound]
  let finite := mkPrivateNameCore `C100a.Checked `C100a.checked._native.native_decide.ax_1_1
  let radial := mkPrivateNameCore `C100a.CheckedAxis `C100a.checkedAxis._native.native_decide.ax_1_1
  let full := standard ++ #[finite,radial]
  for (decl,expected) in [
      (``C100a.periodic_bound_of_check,standard),
      (``C100a.triangle_density_le_of_check,standard),
      (``C100a.cutoff_bracket,standard),
      (``C100a.checked,standard.push finite),
      (``C100a.checkedAxis,standard.push radial),
      (``C100a.triangle_density_le_root,full),
      (``C100a.triangle_density_strict,full),
      (``C100a.triangle_density_le,full),
      (``C100a.triangle_density_lt,full)] do
    let actual ← collectAxioms decl
    unless actual.size == expected.size && expected.all (actual.contains ·) do
      throwError "unexpected axiom set for {decl}: {actual}"
  logInfo "All nine axiom checks passed."
