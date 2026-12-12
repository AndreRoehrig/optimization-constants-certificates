module

public import C100aNative.Check
public import C100aNative.Jet

@[expose] public section

namespace C100a.Radial
open Jet

def stop : Nat := 12288
def steps : Nat := 65536
def rs : Nat := 1099511627776
def grid : Nat := steps*rs
def length : Nat := 36865
def guardBand : Int := 1000000000000
def curvature : Nat := 22000000000000000000

def rootScale : Int := 10^33
def rootFloor : Int := 5744562646538028659850611468218929

def lower (q : Key) :=
  q.1 * rootScale + q.2 * (if q.2 < 0 then rootFloor+1 else rootFloor)
def upper (q : Key) :=
  q.1 * rootScale + q.2 * (if q.2 < 0 then rootFloor else rootFloor+1)

def rd (sc : Nat) (q : Key) : Nat :=
  Nat.sqrt ((lower q * (rs:Int)^2 / ((sc:Int) * rootScale)).toNat)

def goodRadius (sc : Nat) (q : Key) : Bool :=
  let r := rd sc q
  (r:Int)^2 * ((sc:Int)*rootScale) ≤ lower q * (rs:Int)^2 &&
  upper q * (rs:Int)^2 ≤ ((r:Int)+1)^2 * ((sc:Int)*rootScale) &&
  rs ≤ r * stop && r * stop < length * rs

/-- Radius and signed weight. The radius is in units of 1/rs. -/
abbrev Term := Nat × Int
def encode (sc : Nat) (w : Weight) : Term := (rd sc w.1,w.2)
def terms (c : Cert) := c.shells.map (encode c.scale)
def tailCost (z : Term) := Nat.sqrt (z.2.natAbs^2 * rs / (z.1*stop)) + 1
def costOK (z : Term) : Bool := z.2.natAbs^2 * rs ≤ tailCost z ^2 * (z.1*stop)
def second (z : Term) := z.2.natAbs * (z.1+1)^2

def setup (c : Cert) : Bool :=
  0 < c.scale &&
  c.shells.all (fun w => goodRadius c.scale w.1) &&
  (terms c).all costOK &&
  (((terms c).map tailCost).sum : Int) ≤ -A &&
  ((terms c).map second).sum ≤ curvature * rs^2 &&
  ((terms c).map fun x => x.2.natAbs).sum ≤ 10^19

def horner (z : Nat) : Coefs → Int
  | [] => 0
  | a::p => a + (z:Int) * horner z p / (grid:Int)

def sample (tbl : Table) (z : Nat) : Int :=
  horner (z%grid) (piece tbl (z/grid))

def totalValue (tbl : Table) (ws : List Term) (k : Nat) : Int :=
  (ws.map fun t => t.2 * sample tbl (t.1*k)).sum

def slack (tbl : Table) (ws : List Term) (k : Nat) : Int :=
  totalValue tbl ws k - (A+guardBand)*factor

def safe (d : Nat) (v : Int) : Bool :=
  (curvature:Int)*(d:Int)^2*factor ≤ 8*v*(steps:Int)^2

/-- Dyadic subdivision. The cached endpoint arguments are identified with
their exact definition in the soundness proof. -/
def cover (tbl : Table) (ws : List Term) : Nat → Nat → Nat → Int → Int → Bool
  | level,l,r,vl,vr =>
    if safe (r-l) vl && safe (r-l) vr then true
    else match level with
    | 0 => false
    | n+1 =>
      let mid := (l+r)/2
      let vm := slack tbl ws mid
      cover tbl ws n l mid vl vm && cover tbl ws n mid r vm vr

def cell (tbl : Table) (ws : List Term) (i : Nat) :=
  let l := i*steps
  let r := (i+1)*steps
  cover tbl ws 16 l r (slack tbl ws l) (slack tbl ws r)

def verify (c : Cert) : Bool :=
  let ws := terms c
  let tbl := generate length
  setup c && tbl.size == length && validate tbl && (List.range stop).all (cell tbl ws)

end C100a.Radial
