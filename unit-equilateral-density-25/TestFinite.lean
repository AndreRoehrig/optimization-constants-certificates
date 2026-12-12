module

public import C100aNative.Check

@[expose] public section
open C100a

def main : IO Unit := do
  let some c := Parse.decode (← IO.FS.readFile "C100a/certificate.txt") | throw (IO.userError "decode")
  IO.println s!"{c.blocks.length} probes, {c.shells.length} shells, K={c.single}, B={c.bound}, G={c.total}, grouped={sameSums c.pairs c.shells}"
  unless 0 < c.scale && c.single == K && c.bound == B && c.total == G &&
      sameSums c.pairs c.shells do
    throw (IO.userError "incorrect scale, totals or weights")
  for p in c.blocks do
    let clock ← IO.monoMsNow
    let valid := p.rows.all (Row.good p c.scale)
    IO.println s!"n={p.depth} rows={p.rows.length} geometry={valid}"
    (← IO.getStdout).flush
    let t := p.poly
    let building ← IO.monoMsNow
    IO.println s!"built in {building-clock} ms"
    (← IO.getStdout).flush
    let checked := t.check p.bound p.depth
    let done ← IO.monoMsNow
    IO.println s!"ok={checked} in {done-building} ms"
    (← IO.getStdout).flush
    if !(valid && checked) then throw (IO.userError "certificate")
