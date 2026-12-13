module
public import JointNative

@[expose] public section
open C100a C100a.Joint

def main : IO Unit := do
  let start ← IO.monoMsNow
  let log := fun (s : String) => do
    IO.println s!"{(← IO.monoMsNow)-start} ms   {s}"
    (← IO.getStdout).flush
  let load := fun (s : String) => IO.FS.readFile ("C100a/"++s++".txt")
  let some shells := Parse.decode (← load "weights") | throw (IO.userError "invalid weights")
  let some rows := Load.blocks (← load "base") (← load "moves") | throw (IO.userError "invalid rows")
  let some pair := Load.pair (← load "left") (← load "right") | throw (IO.userError "invalid gates")
  let c := {shells with blocks := rows}
  log s!"{rows.length} probes, {c.shells.length} radii, {pair.left.fees.length} + {pair.right.fees.length} charges"
  log s!"K={c.single} B={c.bound} G={c.total} same={sameSums c.pairs c.shells}"
  unless 0 < c.scale && c.single == K && c.bound == B && c.total == G && sameSums c.pairs c.shells do
    throw (IO.userError "aggregate check")
  let p::ps := rows | throw (IO.userError "no blocks")
  unless ps.all (checkProbe pair c.scale) do throw (IO.userError "auxiliary scores")
  log s!"all auxiliary scores passed, {p.rows.length} main rows"
  unless geometry p c.scale do throw (IO.userError "geometry")
  log "all distances checked"
  let split := Poly.peel 36 p.poly
  log "built joint polynomial"
  unless pair.left.cap + pair.right.cap == p.bound do throw (IO.userError "cap")
  for (g,sh,w,v) in [(pair.right,10,9,split.2),(pair.left,14,11,split.1)] do
    unless g.fees.all (Gate.fits g.width) && g.width == sh+(w+w) do throw (IO.userError "size")
    let net := (addFees v g.fees).shrink
    log s!"{g.width} sites, envelope constructed"
    unless g.scan w sh 0 net do throw (IO.userError s!"{g.width} sites failed")
    log s!"{g.width} sites passed"
  log "finite proof checked"

