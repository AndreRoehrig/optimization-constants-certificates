import Export

/-!
# Produce just the additional proof terms

Use the stock lean4export library. The first walk records the names contained
in the archived solution. The second starts a fresh export with fresh indices,
leaving references to those declarations to be resolved by Lean 4.37.0.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `IntegerAbc}] {}
  let known ← IO.FS.withFile "/dev/null" .write fun sink =>
    IO.withStdout (.ofHandle sink) <| M.run env do
      initState env
      dumpConstant `w072955.w765667
      return (← get).visitedConstants
  M.run env do
    initState env
    modify fun st => { st with visitedConstants := known }
    dumpMetadata
    dumpConstant `integerABC
