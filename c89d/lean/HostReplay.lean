import C89dFinite

open C89d.Hosts

def main (args : List String) : IO UInt32 := do
  let [kind, path, limit] := args | throw <| IO.userError "usage: hostReplay six|weighted file number-of-hosts"
  let which ← match kind with
    | "six" => pure Kind.six
    | "weighted" => pure Kind.weighted
    | _ => throw <| IO.userError s!"unknown objective {kind}"
  let some n := limit.toNat? | throw <| IO.userError "invalid host count"
  let some (blocks,hosts) := parse (← IO.FS.readFile path) | throw <| IO.userError "invalid input"
  IO.println s!"Parsed {blocks.size} Gram factors, {hosts.size} representatives."
  let some t := compile blocks | throw <| IO.userError "invalid block"
  if !cover hosts then throw <| IO.userError "incomplete orbit cover"
  IO.println "Exact orbit cover: 268435456 labelled graphs."
  let some worst := minimum which t (hosts.extract 0 n) | throw <| IO.userError "empty host list"
  IO.println s!"Checked {min n hosts.size} coefficients; minimum scaled slack {worst}."
  return if worst ≥ 0 then 0 else 1
