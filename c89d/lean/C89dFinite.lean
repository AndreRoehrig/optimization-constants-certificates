import Std.Data.HashSet

/-! Pure, integer-only checker for the order-eight Gram certificates. An edge
occupies bit j(j-1)/2+i for i<j. Every list of vertex positions below consists
of positions in one labelled eight-vertex graph. -/
namespace C89d.Hosts

def insertEverywhere (a : Nat) : List Nat → List (List Nat)
  | [] => [[a]]
  | b::s => (a::b::s) :: (insertEverywhere a s).map (b::·)

def ordersOf : List Nat → List (List Nat)
  | [] => [[]]
  | a::s => (ordersOf s).flatMap (insertEverywhere a)

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

@[inline] def tri (n : Nat) := n*(n-1)/2
@[inline] def edge (g x y : Nat) : Nat :=
  (g >>> (if x < y then tri y + x else tri x + y)) &&& 1

def induced (g : Nat) (a : Array Nat) : Nat := Id.run do
  let mut result := 0
  for j in [:a.size] do
    for i in [:j] do
      result := result ||| (edge g a[i]! a[j]! <<< (tri j+i))
  return result

structure Raw where
  k : Nat
  root : Nat
  flags : Array Nat
  factors : Array (Array Int)
deriving Inhabited

def tokens (s : String) : List String := (s.splitOn " ").filter (· != "")
def naturals (s : String) : Option (Array Nat) := (·.toArray) <$> (tokens s).mapM String.toNat?
def integers (s : String) : Option (Array Int) := (·.toArray) <$> (tokens s).mapM String.toInt?

def parse (text : String) : Option (Array Raw × Array Nat) := do
  let lines := (text.splitOn "\n").toArray
  guard (lines[0]? == some "170")
  let mut position := 1
  let mut blocks := #[]
  for _ in [:170] do
    let #[k, root, width, rank] ← naturals (← lines[position]?) | none
    guard (k == 0 || k == 2 || k == 4 || k == 6)
    guard (root < 2^(tri k) && 0 < width && width ≤ 272 && 0 < rank && rank ≤ 272)
    let flags ← naturals (← lines[position+1]?)
    guard (flags.size == width)
    position := position+2
    let mut factors := #[]
    for _ in [:width] do
      let row ← integers (← lines[position]?)
      guard (row.size == rank)
      position := position+1
      factors := factors.push row
    blocks := blocks.push ⟨k, root, flags, factors⟩
  let hosts ← naturals (← lines[position]?)
  guard (hosts[0]? == some 12346 && hosts.size == 12347)
  guard (lines.size == position+2 && lines[position+1]? == some "")
  return (blocks, hosts.extract 1 hosts.size)

structure Block where
  width : Nat
  flags : Array Nat
  gram : Array Int
deriving Inhabited

/-- The zero flag index means that the feature vector is zero. -/
def compileBlock (b : Raw) : Option Block := do
  let k := b.k
  let m := (8-k)/2
  let width := b.flags.size
  let mut flag := Array.replicate (2^(tri (k+m)-tri k)) 0
  let tailOrders := (ordersOf (List.range m)).map fun p =>
    ((List.range k) ++ p.map (·+k)).toArray
  for f in [:width] do
    let label := b.flags[f]!
    guard (label < 2^(tri (k+m)) && label % 2^(tri k) == b.root)
    for order in tailOrders do
      let target := (induced label order) >>> tri k
      let old := flag[target]!
      guard (old == 0 || old == f+1)
      flag := flag.set! target (f+1)
  let mut gram := Array.replicate (width*width) (0 : Int)
  for i in [:width] do
    let v := b.factors[i]!
    for j in [:i+1] do
      let u := b.factors[j]!
      let mut dot : Int := 0
      for r in [:v.size] do dot := dot + v[r]! * u[r]!
      gram := (gram.set! (i*width+j) dot).set! (j*width+i) dot
  return ⟨width, flag, gram⟩

structure Order where
  block : Nat
  relabelBits : Array Nat
deriving Inhabited

structure Tables where
  blocks : Array Block
  orders : Array (Array (Array Order))
deriving Inhabited

def compile (raw : Array Raw) : Option Tables := do
  let mut families := (Array.range 4).map fun t =>
    Array.replicate (2^(tri (2*t))) (#[] : Array Order)
  let mut blocks := #[]
  for b in raw do
    let k := b.k
    let mut family := families[k/2]!
    for p in ordersOf (List.range k) do
      let perm := p.toArray
      let rt := induced b.root perm
      let maps := (Array.range (2^k)).map fun mask => Id.run do
        let mut newBits := 0
        for i in [:k] do newBits := newBits ||| (((mask >>> i) &&& 1) <<< perm[i]!)
        return newBits
      family := family.modify rt (·.push ⟨blocks.size, maps⟩)
    families := families.set! (k/2) family
    blocks := blocks.push (← compileBlock b)
  return ⟨blocks, families⟩

def positions (mask n : Nat) : Array Nat :=
  (Array.range n).filter fun i => mask.testBit i

structure Scheme where
  roots : Array Nat
  other : Array Nat
  halves : Array (Array Nat × Array Nat)
  weight : Int
deriving Inhabited

def schemes : Array Scheme := Id.run do
  let mut result := #[]
  for mask in [:256] do
    let roots := positions mask 8
    let k := roots.size
    if k ≤ 6 && k % 2 == 0 then
      let other := positions (255 ^^^ mask) 8
      let m := other.size/2
      let full := 2^other.size-1
      let mut halves := #[]
      for left in [:full] do
        if left.testBit 0 then
          let a := positions left other.size
          if a.size == m then halves := halves.push (a, positions (full ^^^ left) other.size)
      result := result.push ⟨roots, other, halves, (2*(factorial m)^2 : Nat)⟩
  return result

@[inline] def tailIndex (g k : Nat) (tail other attachments : Array Nat) : Nat := Id.run do
  let mut bits := 0
  for j in [:tail.size] do
    let v := tail[j]!
    let offset := tri (k+j)-tri k
    bits := bits ||| (attachments[v]! <<< offset)
    for i in [:j] do
      bits := bits ||| (edge g other[v]! other[tail[i]!]! <<< (offset+k+i))
  return bits

/-- Numerator of the square terms, with common denominator 8! times the
square of the scale of the factor vectors. Each pair of tails is processed
once, with both tail orders and all internal orders in its integer weight. -/
def squareSum (table : Tables) (g : Nat) : Int := Id.run do
  let mut total : Int := 0
  for s in schemes do
    let k := s.roots.size
    let rt := induced g s.roots
    let original := s.other.map fun y => Id.run do
      let mut bits := 0
      for i in [:k] do bits := bits ||| (edge g s.roots[i]! y <<< i)
      return bits
    for rel in table.orders[k/2]![rt]! do
      let block := table.blocks[rel.block]!
      let attach := original.map fun a => rel.relabelBits[a]!
      for (left,right) in s.halves do
        let i := block.flags[tailIndex g k left s.other attach]!
        let j := block.flags[tailIndex g k right s.other attach]!
        if i != 0 && j != 0 then
          total := total + s.weight * block.gram[(i-1)*block.width+(j-1)]!
  return total

def cliqueMasks (k : Nat) : Array Nat := Id.run do
  let mut out := #[]
  for bits in [:256] do
    let vertices := positions bits 8
    if vertices.size == k then
      let mut mask := 0
      for j in [:k] do
        for i in [:j] do mask := mask ||| (1 <<< (tri vertices[j]!+vertices[i]!))
      out := out.push mask
  return out

def cliqueCount (g : Nat) (masks : Array Nat) : Int :=
  (masks.foldl (fun count m => if (g &&& m) == m then count+1 else count) (0 : Nat) : Nat)

inductive Kind | six | weighted deriving Repr, DecidableEq

def slack (which : Kind) (t : Tables) (g : Nat) : Int :=
  let other := (2^28-1) ^^^ g
  match which with
  | .six =>
    let den : Int := 40320*10^24
    let mono := cliqueCount g (cliqueMasks 6) + cliqueCount other (cliqueMasks 6)
    (mono*(den/28) - squareSum t g - squareSum t other)*250000000000000 -
      8280981029*den
  | .weighted =>
    let den : Int := 40320*10^14
    cliqueCount other (cliqueMasks 5)*(den/56) +
      cliqueCount g (cliqueMasks 7)*982563*(den/80000) -
      squareSum t g - 19779979*(den/100000000000)

/-- All orderings of nondecreasing degree. The multiplicity of the least
adjacency mask gives the order of the automorphism group. -/
def canonical (g : Nat) : Nat × Nat := Id.run do
  let degrees := (Array.range 8).map fun x =>
    (Array.range 8).foldl (fun s y => if x == y then s else s + edge g x y) 0
  let mut orders := [[]]
  for d in [:8] do
    let group := (List.range 8).filter fun x => degrees[x]! == d
    if !group.isEmpty then
      let perms := ordersOf group
      orders := orders.flatMap fun p => perms.map fun q => p++q
  let mut best := 2^28
  let mut count := 0
  for p in orders do
    let mask := induced g p.toArray
    if mask < best then
      best := mask
      count := 1
    else if mask == best then count := count+1
  return (best,count)

def cover (hosts : Array Nat) : Bool := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut size := 0
  for g in hosts do
    if g ≥ 2^28 then return false
    let (c,a) := canonical g
    if a == 0 || 40320%a != 0 || seen.contains c then return false
    seen := seen.insert c
    size := size + 40320/a
  return hosts.size == 12346 && size == 2^28

def minimum (which : Kind) (t : Tables) (hosts : Array Nat) : Option Int :=
  hosts.foldl (fun acc g =>
    let s := slack which t g
    some (acc.elim s (min s))) none

def verify (which : Kind) (text : String) : Bool := (do
  let (blocks, hosts) ← parse text
  let t ← compile blocks
  guard (cover hosts)
  let worst ← minimum which t hosts
  return decide (0 ≤ worst) : Option Bool).getD false

end C89d.Hosts
