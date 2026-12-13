module

public import C100aNative.Cube

@[expose] public section

namespace C100a

/-- A key (a,b) denotes a squared distance (a + b√33)/scale. -/
abbrev Key := Int × Int
abbrev Weight := Key × Int

structure Point where
  a : Int
  b : Int
  c : Int
  d : Int
deriving Inhabited

inductive Row where
  | one (w : Int) (i : Nat)
  | two (w : Int) (i j : Nat)
  | tri (w : Int) (i j k : Nat)
  | move (w : Int) (s t : List Nat)
deriving Inhabited

structure Probe where
  depth : Nat
  sx : Nat
  sy : Nat
  bound : Int
  pts : Array Point := #[]
  rows : List Row := []
deriving Inhabited

structure Cert where
  scale : Nat
  blocks : List Probe := []
  shells : List Weight := []
deriving Inhabited

def Probe.pt (P : Probe) (i : Nat) : Point := P.pts[i]?.getD default

def Probe.dist (P : Probe) (i j : Nat) : Key :=
  let x := P.pt i
  let y := P.pt j
  let a := x.a - y.a
  let b := x.b - y.b
  let c := x.c - y.c
  let d := x.d - y.d
  ((P.sx : Int) * (a*a+33*b*b) + (P.sy : Int) * (c*c+33*d*d),
   2*((P.sx : Int)*a*b+(P.sy : Int)*c*d))

def Row.good (P : Probe) (scale : Nat) : Row → Bool
  | .one .. | .two .. => true
  | .tri _ i j k =>
    let unit : Key := (scale,0)
    P.dist i j == unit && P.dist j k == unit && P.dist k i == unit
  | .move _ s t =>
    let ps := s.zip t
    s.length == t.length && ps.all fun a => ps.all fun b =>
      P.dist a.1 b.1 == P.dist a.2 b.2

def Row.insert (p : Poly) : Row → Poly
  | .one w i => p.plus (.mono w [i])
  | .two w i j => p.plus (.mono w [i,j])
  | .tri w i j k => p.plus (.mono w [i,j,k])
  | .move w s t => (p.plus (.mono w s)).plus (.mono (-w) t)

def Row.single : Row → Int
  | .one w _ => w
  | _ => 0

def Row.pair (P : Probe) : Row → Option Weight
  | .two w i j => some (P.dist i j, w)
  | _ => none

def Probe.poly (P : Probe) : Poly :=
  P.rows.foldl Row.insert (.const 0)

def Probe.ok (scale : Nat) (P : Probe) : Bool :=
  P.rows.all (Row.good P scale) && P.poly.check P.bound P.depth

def Probe.single (P : Probe) := (P.rows.map Row.single).sum
def Probe.pairs (P : Probe) := P.rows.filterMap (Row.pair P)

def Cert.single (C : Cert) := (C.blocks.map Probe.single).sum
def Cert.bound (C : Cert) := (C.blocks.map Probe.bound).sum
def Cert.pairs (C : Cert) := C.blocks.flatMap Probe.pairs
def Cert.total (C : Cert) := (C.shells.map Prod.snd).sum

/-- Combining terms with equal squared distance. Zero coefficients are
permitted at unused keys, even if they are absent in the final list. -/
def coeff (q : Key) (ws : List Weight) : Int :=
  (ws.map fun w => if w.1 = q then w.2 else 0).sum

def sameSums (u v : List Weight) : Bool :=
  (u ++ v).all fun w => coeff w.1 u == coeff w.1 v

def K : Int := 4337367578648955046593838702312924733701664
def B : Int := 2306387504107518887048000927816849685111522
def G : Int := -107776777797849476803090811421733121028464
def A : Int := -147880305376506040240094563287328500205416

def Cert.ok (C : Cert) : Bool :=
  0 < C.scale && C.single == K && C.bound == B && C.total == G &&
  sameSums C.pairs C.shells && C.blocks.all (Probe.ok C.scale)

namespace Parse

def row : List String → Option Row
  | ["S",w,i] => do return .one (← w.toInt?) (← i.toNat?)
  | ["S",w,i,j] => do return .two (← w.toInt?) (← i.toNat?) (← j.toNat?)
  | ["S",w,i,j,k] => do return .tri (← w.toInt?) (← i.toNat?) (← j.toNat?) (← k.toNat?)
  | ["M",w,code] => do
    let ids := code.toList.map fun c => c.toNat - 65
    let n := ids.length / 2
    return .move (← w.toInt?) (ids.take n) (ids.drop n)
  | _ => none

def decode (input : String) : Option Cert := do
  let den::lines := input.splitOn "\n" | none
  let sc ← den.toNat?
  let mut probes : List Probe := []
  let mut weights : List Weight := []
  let mut active : Option Probe := none
  for line in lines do
    if line.isEmpty then continue
    match line.splitOn " " with
    | ["P",n,sx,sy,b] =>
      if let some a := active then probes := a :: probes
      active := some {depth := ← n.toNat?, sx := ← sx.toNat?, sy := ← sy.toNat?,
                      bound := ← b.toInt?}
    | ["W",a,b,w] =>
      weights := ((← a.toInt?, ← b.toInt?), ← w.toInt?) :: weights
    | "M" :: _ | "S" :: _ =>
      let some a := active | none
      active := some {a with rows := (← row (line.splitOn " ")) :: a.rows}
    | [a,b,c,d] =>
      let some r := active | none
      active := some {r with pts := r.pts.push ⟨← a.toInt?, ← b.toInt?, ← c.toInt?, ← d.toInt?⟩}
    | _ => return ← none
  if let some a := active then probes := a :: probes
  return {scale:=sc, blocks:=probes, shells:=weights.reverse}

end Parse

end C100a
