module
import Lean.CoreM
import Lean.Replay
import all LeanExport.Parse

/-!
# Replay the archived abc proof and its integer consequence

Share primitive types and arithmetic only. Namespace the other declarations so
the archived Mathlib cannot interfere with the Mathlib used by the gap proof.
The Lean kernel checks every declaration we add. A new axiom is an error.
-/

open Lean

namespace LeanExport.Parse

/-- Only the common kernel vocabulary is identified between the two libraries.
In particular Decidable and the implementation of gcd are allowed to differ. -/
def shared (n : Name) : Bool :=
  [`propext, `Classical.choice, `Quot.sound, `Quot, `Quot.mk, `Quot.lift, `Quot.ind,
   `Eq, `Eq.refl, `Eq.rec, `Iff, `Iff.intro, `Iff.rec, `Nonempty, `Nonempty.intro, `Nonempty.rec,
   `And, `And.intro, `And.rec, `And.casesOn, `And.left, `And.right,
   `Exists, `Exists.intro, `Exists.rec, `Bool, `Bool.false, `Bool.true, `Bool.rec,
   `Nat, `Nat.zero, `Nat.succ, `Nat.rec, `Nat.le, `Nat.le.refl, `Nat.le.step, `Nat.le.rec,
   `Nat.add, `Nat.mul, `Nat.sub, `Nat.pow, `Nat.beq, `Nat.ble,
   `Nat.div, `Nat.mod, `Nat.shiftLeft, `Nat.shiftRight,
   `Nat.div_eq_sub_div, `Nat.mod_eq_of_lt, `Nat.div_zero, `Nat.mod_zero, `Nat.div_lt_self,
   `Nat.mod_add_div, `Nat.zero_div, `Nat.div_add_mod, `Nat.mod_eq_sub_mod, `Nat.div_le_self,
   `Nat.succ_div_of_dvd, `Nat.div_eq_of_lt, `Nat.le_div_iff_mul_le, `Nat.mod_lt,
   `Nat.log2_terminates, `Nat.mul_add_div,
   `optParam, `outParam, `semiOutParam].contains n

/-- Decode a literal in the archive's own copy of the string library,
using the same expansion as the kernel for String literals. -/
def archivedString (s : String) : Expr :=
  let char := mkConst `Archived.Char
  let nil := mkApp (mkConst `Archived.List.nil [.zero]) char
  let chars := s.toList.foldr (fun c tail =>
    let head := mkApp (mkConst `Archived.Char.ofNat) (mkRawNatLit c.toNat)
    mkApp3 (mkConst `Archived.List.cons [.zero]) char head tail) nil
  mkApp (mkConst `Archived.String.ofList) chars

/-- The pinned exporter assigns successive indices to names, starting at one. -/
def isolatedNames (ids : Std.HashSet Nat)
    (prior : Std.HashSet Name) : M (Std.HashSet Name) := do
  let mut declared := prior
  parseMdata
  let mut names : Array Name := #[.anonymous]
  repeat
    let line ← (← get).stream.getLine
    if line.isEmpty then break
    if line.startsWith "{\"in\":" then
      let data ← parseJsonObj line
      let some (.num (i : Nat)) := data["in"]? | fail "Missing name index"
      if i != names.size then fail "Out of order name"
      let n ← match data["str"]?, data["num"]? with
        | some (.obj s), none => do
          let some (.num (pre : Nat)) := s["pre"]? | fail "Missing prefix"
          let some (.str x) := s["str"]? | fail "Missing string"
          let some p := names[pre]? | fail "Bad prefix"
          pure (Name.str p x)
        | none, some (.obj s) => do
          let some (.num (pre : Nat)) := s["pre"]? | fail "Missing prefix"
          let some (.num (x : Nat)) := s["i"]? | fail "Missing number"
          let some p := names[pre]? | fail "Bad prefix"
          pure (Name.num p x)
        | _, _ => fail "Bad name"
      names := names.push n
      if ids.contains i then declared := declared.insert n
      addName i (if !declared.contains n || shared n then n else `Archived ++ n)
    else if line.startsWith "{\"app\":" then
      let data ← parseJsonObj line
      let some (.num (i : Nat)) := data["ie"]? | fail "Missing expression index"
      let some app := data["app"]? | fail "Missing application"
      let e ← parseExprApp app
      -- autoParam A stx reduces to A. Erase the archived syntax annotation
      -- just as the kernel does when it generates recursors.
      addExpr i (if e.isAppOfArity `Archived.autoParam 2 then e.appFn!.appArg! else e)
    else if line.contains "\"strVal\":" then
      let data ← parseJsonObj line
      let some (.num (i : Nat)) := data["ie"]? | fail "Missing expression index"
      let some (.str s) := data["strVal"]? | fail "Missing string literal"
      addExpr i (archivedString s)
    else
      parseItem line
  return declared

end LeanExport.Parse

def loadProof (prior : Std.HashSet Name) (src : String) :
    IO (Std.HashSet Name × Std.HashMap Name ConstantInfo) := do
  let rows := (← IO.FS.readFile (src ++ ".ids")).splitOn "\n"
  let ids := Std.HashSet.ofList (rows.filterMap String.toNat?)
  IO.FS.withFile src .read fun h => do
    let (declared, st) ← LeanExport.Parse.M.run (LeanExport.Parse.isolatedNames ids prior) (.ofHandle h)
    return (declared, st.constMap)

/-- Keep the transitive dependencies of the two theorems. As the arithmetic
lemmas above now come from Init, we no longer need their old implementations.
Follow every reference in both types and proofs, and keep inductive families
together. A reference absent from both libraries is an error. -/
def dependencyClosure (base : Environment) (available : Std.HashMap Name ConstantInfo)
    (roots : List Name) : IO (Std.HashMap Name ConstantInfo) := do
  let mut needed : Std.HashMap Name ConstantInfo := {}
  let mut pending := roots.toArray
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if needed.contains n || base.contains n then continue
    let some c := available[n]? | throw <| IO.userError s!"Unresolved declaration {n}"
    needed := needed.insert n c
    for dep in c.getUsedConstantsAsSet do
      pending := pending.push dep
    if let .inductInfo v := c then
      for family in v.all do
        pending := pending.push family
        let recName := Name.str family "rec"
        if available.contains recName then pending := pending.push recName
  return needed

public def main (args : List String) : IO Unit := do
  let [source, supplement, dest] := args |
    throw <| IO.userError "Expected the proof export, the integer lemma export and the output path"
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Init}] {}
  let mut todo : Std.HashMap Name ConstantInfo := {}
  let mut names := {}
  for src in [source,supplement] do
    let (more, parsed) ← loadProof names src
    names := more
    for (n,c) in parsed do
      if base.contains n then continue
      if c.isUnsafe || c.isPartial || n.getRoot != `Archived then
        throw <| IO.userError s!"Unsupported declaration {n}"
      if let .axiomInfo _ := c then throw <| IO.userError s!"Unexpected axiom {n}"
      if todo.contains n then throw <| IO.userError s!"Duplicate declaration {n}"
      todo := todo.insert n c
    IO.println s!"Parsed {parsed.size} declarations"
    (← IO.getStdout).flush
  let roots := [`Archived.w072955.w765667, `Archived.integerABC]
  todo ← dependencyClosure base todo roots
  IO.println s!"Checking {todo.size} declarations outside Init"
  (← IO.getStdout).flush
  let checked ← (base.setMainModule `IntegerAbc).toKernelEnv.replay todo
  let env := Environment.ofKernelEnv checked
  for n in roots do
    let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"Missing theorem {n}"
  IO.println "Replay complete. Writing the checked module."
  (← IO.getStdout).flush
  writeModule env dest
  IO.println "The current Lean kernel accepted the integer abc dependency."
