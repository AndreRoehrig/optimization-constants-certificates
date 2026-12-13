module

public import Std

@[expose] public section

/-! Integer polynomial certificates. All coefficients use a common fixed scale.
The generator is untrusted. The verifier checks the differential residual of
every piece, including the singular initial point, and both matching conditions. -/
namespace C100a.Jet

abbrev Coefs := List Int
def factor : Int := 10^40
def tolerance : Int := 10^15

def derivAux (i : Nat) : Coefs → Coefs
  | [] => []
  | a::p => (i:Int)*a :: derivAux (i+1) p

def diff (p : Coefs) := derivAux 1 p.tail

def add : Coefs → Coefs → Coefs
  | [],q => q
  | p,[] => p
  | a::p,b::q => (a+b) :: add p q

def times (k : Int) (p : Coefs) := p.map fun a => k*a

def norm1 (p : Coefs) := (p.map Int.natAbs).sum

def initial (p : Coefs) := p.headD 0

/-- The residual of (n+x)(p''+p)+p'. -/
def residual (n : Nat) (p : Coefs) : Coefs :=
  let q := add (diff (diff p)) p
  add (add (times n q) (0::q)) (diff p)

def validPiece (n : Nat) (p : Coefs) : Bool :=
  let r := residual n p
  (n != 0 || initial r == 0) && norm1 r ≤ tolerance.toNat &&
    norm1 (diff p) ≤ 3 * factor.toNat && p.length ≤ 40

abbrev Table := Array Coefs
def piece (tbl : Table) (i : Nat) : Coefs := tbl[i]?.getD []

def connected (tbl : Table) (n : Nat) : Bool :=
  let p := piece tbl n
  match n with
  | 0 => initial p == factor && initial (diff p) == 0
  | k+1 => initial p == (piece tbl k).sum &&
           initial (diff p) == (diff (piece tbl k)).sum

def matchesAtOne (p : Coefs) : Bool :=
  75 * factor ≤ 100 * p.sum && 100 * p.sum ≤ 77 * factor &&
  -45 * factor ≤ 100 * (diff p).sum && 100 * (diff p).sum ≤ -43 * factor

def validate (tbl : Table) : Bool :=
  0 < tbl.size && matchesAtOne (piece tbl 0) &&
  (List.range tbl.size).all fun i => connected tbl i && validPiece i (piece tbl i)

/-- Suggested coefficients obtained by matching powers of the local variable. -/
def generatePiece (n : Nat) (a b : Int) : Coefs := Id.run do
  let mut p := #[a,b]
  for k in [:32] do
    let u := (k:Int) + 1
    let v := (k:Int) + 2
    let z := (n:Int)
    let r := if n == 0 then -p[k]! / (v*v)
      else -(z*p[k]! + u*u*p[k+1]! + (if k == 0 then 0 else p[k-1]!)) / (z*u*v)
    p := p.push r
  return p.toList

def generate (size : Nat) : Table := Id.run do
  let mut a := factor
  let mut b := (0:Int)
  let mut t := #[]
  for n in [:size] do
    let p := generatePiece n a b
    a := p.sum
    b := (diff p).sum
    t := t.push p
  return t

end C100a.Jet
