module

public import JointNative.Forest

@[expose] public section

namespace C100a.Joint

structure Pair where
  left : Goal
  right : Goal
deriving Inhabited

def Pair.check (s : Pair) (bound : Int) (p : Poly) : Bool :=
  let a := Poly.peel 36 p
  s.left.cap + s.right.cap == bound &&
    s.left.check 14 11 a.1 && s.right.check 10 9 a.2

theorem Pair.check_sound {s : Pair} {b : Int} {p : Poly}
    (h : s.check b p = true) (x : Bits) : p.val x ≤ b := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  rw [Poly.val_peel 36 p x,← h.1.1]
  exact Int.add_le_add (Goal.check_sound h.1.2 x) (Goal.check_sound h.2 _)

/-- A checked cache avoids recomputing the algebraic distances at each occurrence. -/
def matrix (p : Probe) : Array (Array Key) :=
  Array.ofFn (fun i : Fin p.pts.size => Array.ofFn (fun j : Fin p.pts.size => p.dist i j))

def access (p : Probe) (m : Array (Array Key)) (i j : Nat) : Key :=
  if i < p.pts.size && j < p.pts.size then
    ((m[i]?.getD #[])[j]?).getD default
  else p.dist i j

theorem cache_ok (p : Probe) : access p (matrix p) = p.dist := by
  funext i j
  unfold access
  split
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    simp [matrix,h.1,h.2]
  · rfl

def good (p : Probe) (sc : Nat) (get : Nat → Nat → Key) : Row → Bool
  | .move _ s t =>
    let ps := s.zip t
    s.length == t.length && ps.all fun a => ps.all fun b =>
      get a.1 b.1 == get a.2 b.2
  | r => r.good p sc

def geometry (p : Probe) (sc : Nat) :=
  p.rows.all (good p sc (access p (matrix p)))

theorem geometry_ok (p : Probe) (sc : Nat) :
    geometry p sc = p.rows.all (Row.good p sc) := by
  have e : good p sc p.dist = Row.good p sc := by funext r; cases r <;> rfl
  rw [geometry,cache_ok,e]

def checkProbe (s : Pair) (sc : Nat) (p : Probe) : Bool :=
  geometry p sc &&
    if p.depth == 64 then s.check p.bound p.poly else p.poly.check p.bound p.depth

theorem probe_sound {s : Pair} {sc : Nat} {p : Probe} (h : checkProbe s sc p = true) :
    p.rows.all (Row.good p sc) = true ∧ ∀ x, p.poly.val x ≤ p.bound := by
  rw [checkProbe,geometry_ok,Bool.and_eq_true] at h
  refine ⟨h.1,?_⟩
  have e := h.2
  split at e
  · exact Pair.check_sound e
  · exact Poly.check_sound e

def check (s : Pair) (c : Cert) : Bool :=
  0 < c.scale && c.single == K && c.bound == B && c.total == G &&
  sameSums c.pairs c.shells && c.blocks.all (checkProbe s c.scale)

namespace Load

def movement (line : String) : Option Row := do
  let [m,w,c] := line.splitOn " " | none
  let factor := match m with
    | "0" => unitCost
    | "1" => (603311721818000000000000 : Int)
    | "2" => 116311892982048570198490200000
    | _ => 1
  let ids := c.toList.map fun i => i.toNat-65
  let n := ids.length/2
  return .move (factor*(← w.toInt?)) (ids.take n) (ids.drop n)

def blocks (base moves : String) : Option (List Probe) := do
  let b ← Parse.decode base
  let p::ps := b.blocks | none
  let mut rows := p.rows
  for l in moves.splitOn "\n" do
    if !l.isEmpty then rows := (← movement l) :: rows
  return {p with rows}::ps

def tree (a : Array Nat) : List Nat → Nat → Gate
  | [],i => .endp (a[i]?.getD 0)
  | j::js,i => .ask j (tree a js (2*i)) (tree a js (2*i+1))

def block (width : Nat) (s : String) : Option Goal := do
  let h::ls := s.splitOn "\n" | none
  let mut gs := []
  for line in ls do
    if !line.isEmpty then
      let [ix,z] := line.splitOn " : " | none
      let js ← (ix.splitOn " ").mapM String.toNat?
      let a ← (z.splitOn " ").mapM String.toNat?
      if a.length != 2^js.length then none
      gs := tree a.toArray js 0 :: gs
  return ⟨← h.toInt?,width,gs.reverse⟩

def pair (a b : String) : Option Pair := do
  return ⟨← block 36 a,← block 28 b⟩

end Load
end C100a.Joint

