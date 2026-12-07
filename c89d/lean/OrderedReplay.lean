import C89dDirect

open C89d.Hosts C89d.Direct

def main (args : List String) : IO UInt32 := do
  let [kind,path,walk,low,high] := args | throw <| IO.userError "usage: orderedReplay kind path walk first end"
  let which := if kind == "six" then Kind.six else Kind.weighted
  let some lo := low.toNat? | throw <| IO.userError "invalid start"
  let some hi := high.toNat? | throw <| IO.userError "invalid end"
  let lines := ((← IO.FS.readFile walk).splitOn "\n").toArray
  let some moves := naturals lines[1]! | throw <| IO.userError "bad walk"
  let some (blocks,hosts) := parse (← IO.FS.readFile path) | throw <| IO.userError "invalid input"
  let some d := prepare blocks | throw <| IO.userError "invalid factors"
  let moves := moves.toList
  let mut worst : Option Int := none
  for h in hosts.extract lo hi do
    let s := sweep (ordered which d) moves (BitVec.ofNat 28 h)
    worst := some (worst.elim s (min s))
  IO.println s!"hosts [{lo},{hi}), exact minimum ordered sum {worst}"
  return if worst.any (· ≥ 0) then 0 else 1
