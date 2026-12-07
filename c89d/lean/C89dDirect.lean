import C89dFinite

/-! An independent ordered-host evaluator. The certificate inequality is
symmetrized over actual adjacent vertex transpositions. An unsigned word
uses the lower triangle of the adjacency matrix in column order. -/
namespace C89d.Direct
open Hosts
abbrev Word := BitVec 28

@[inline] def exchange (g mask : Word) (d : Nat) : Word :=
  let x := (g ^^^ (g >>> d)) &&& mask
  g ^^^ x ^^^ (x <<< d)

def swap (g : Word) : Nat → Word
  | 0 => (exchange g 2131018 1)
  | 1 => (exchange (exchange g 1 1) 4262032 1)
  | 2 => (exchange (exchange g 6 2) 8524032 1)
  | 3 => (exchange (exchange g 56 3) 17047552 1)
  | 4 => (exchange (exchange g 960 4) 34078720 1)
  | 5 => (exchange (exchange g 31744 5) 67108864 1)
  | 6 => (exchange g 2064384 6)
  | _ => g

structure Index where
  flags : Array Nat
  gram : Array Int
  factors : Array (Array Int)
  width : Nat
  rank : Nat
deriving Inhabited

abbrev Family := Array Index
abbrev Data := Array Family

def prepare (raw : Array Raw) : Option Data := do
  let mut result := (Array.range 4).map fun t => Array.replicate (2^tri (2*t)) (default : Index)
  for b in raw do
    let t ← compileBlock b
    let idx := b.k/2
    let family := result[idx]!
    guard (family[b.root]!.width == 0)
    let cell : Index := ⟨t.flags, t.gram, b.factors, t.width, b.factors[0]!.size⟩
    result := result.set! idx (family.set! b.root cell)
  return result

@[inline] def lookup (b : Index) (i j : Nat) : Int :=
  if b.width == 0 then 0 else
    let x := b.flags[i]!
    let y := b.flags[j]!
    if x == 0 || y == 0 then 0 else b.gram[(x-1)*b.width+(y-1)]!

@[inline] def term (fam : Family) (d left right : Nat) : Int :=
  lookup fam[left % (2^d)]! (left >>> d) (right >>> d)

@[inline] def right0 (g : Nat) : Nat :=
  ((g >>> 14) &&& 1) ||| ((g >>> 18) &&& 6) ||| ((g >>> 22) &&& 56)
@[inline] def right2 (g : Nat) : Nat :=
  (g &&& 1) ||| ((g >>> 9) &&& 6) ||| ((g >>> 12) &&& 24) ||| ((g >>> 15) &&& 224) ||| ((g >>> 18) &&& 768)
@[inline] def right4 (g : Nat) : Nat :=
  (g &&& 63) ||| ((g >>> 9) &&& 960) ||| ((g >>> 11) &&& 15360) ||| ((g >>> 13) &&& 16384)
@[inline] def right6 (g : Nat) : Nat :=
  (g &&& 32767) ||| ((g >>> 6) &&& 2064384)

@[inline] def squares (d : Data) (g : Nat) : Int :=
  term d[0]! 0 (g &&& 63) (right0 g) +
  term d[1]! 1 (g &&& 1023) (right2 g) +
  term d[2]! 6 (g &&& 32767) (right4 g) +
  term d[3]! 15 (g &&& 2097151) (right6 g)

@[inline] def ordered (which : Kind) (d : Data) (w : Word) : Int :=
  let g := w.toNat
  let other := (~~~w).toNat
  match which with
  | .six =>
    let mono : Int := if g &&& 32767 == 0 || g &&& 32767 == 32767 then 1 else 0
    mono*10^24 - squares d g - squares d other - 8280981029*4000000000
  | .weighted =>
    let red : Int := if g &&& 1023 == 0 then 1 else 0
    let blue : Int := if g &&& 2097151 == 2097151 then 1 else 0
    red*10^14 + blue*982563*10^10 - squares d g - 19779979*1000

def sweep (f : Word → Int) (moves : List Nat) (w : Word) : Int :=
  (moves.foldl (fun (s : Word × Int) i =>
    let v := swap s.1 i
    (v, s.2 + f v)) (w,f w)).2

def checked (which : Kind) (d : Data) (moves : List Nat) (hosts : Array Nat) (lo hi : Nat) : Bool :=
  (hosts.extract lo hi).all fun h => decide (0 ≤ sweep (ordered which d) moves (BitVec.ofNat 28 h))

end C89d.Direct
