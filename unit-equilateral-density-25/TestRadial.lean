module

public import C100aNative.Radial

@[expose] public section
open C100a C100a.Jet C100a.Radial

def main : IO Unit := do
  let some c := Parse.decode (← IO.FS.readFile "C100a/certificate.txt") | throw (IO.userError "decode")
  let ws := terms c
  IO.println s!"setup={setup c} tail={(ws.map tailCost).sum} cap={-A}"
  (← IO.getStdout).flush
  unless setup c do throw (IO.userError "invalid radial setup")
  let t := generate Radial.length
  IO.println s!"table size={t.size} validate={validate t}"
  (← IO.getStdout).flush
  if t.size != Radial.length || !validate t then
    for i in [:t.size] do
      if !validPiece i (piece t i) then
        IO.println s!"bad piece {i}: {norm1 (residual i (piece t i))}"
        break
    throw (IO.userError "invalid polynomial table")
  let start ← IO.monoMsNow
  for i in [:stop] do
    if !cell t ws i then
      throw (IO.userError s!"violated at {i}")
    if i%512==0 then
      IO.println s!"up to {i} elapsed {((← IO.monoMsNow)-start)}ms"
      (← IO.getStdout).flush
  IO.println "all cells verified"
