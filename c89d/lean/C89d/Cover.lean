import C89dFinite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-! Exhaustive classification by one-vertex extension. Each entry in the
candidate table supplies a target graph and the images of the vertices.
Every entry is checked. The induction applies the checked table to an
arbitrary symmetric loopless Boolean adjacency matrix. -/
namespace C89d.Cover

abbrev Graph (n : Nat) := Fin n → Fin n → Bool
def Simple {n : Nat} (G : Graph n) : Prop :=
  (∀ i, G i i = false) ∧ (∀ i j, G i j = G j i)
def Iso {n : Nat} (G H : Graph n) : Prop :=
  ∃ p : Equiv.Perm (Fin n), ∀ i j, G i j = H (p i) (p j)
def graph (n word : Nat) : Graph n := fun i j =>
  if i = j then false else (Hosts.edge word i.val j.val == 1)

def extend {n : Nat} (G : Graph n) (a : Fin n → Bool) : Graph (n+1) :=
  fun i j => Fin.lastCases (Fin.lastCases false a j)
    (fun u => Fin.lastCases (a u) (fun v => G u v) j) i

def extendPerm {n : Nat} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.lastCases (Fin.last n) (fun x => (p x).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun x => (p.symm x).castSucc)
  left_inv := Fin.lastCases (by simp) (fun x => by simp)
  right_inv := Fin.lastCases (by simp) (fun x => by simp)

def Covered {n : Nat} (r : Fin (s+1) → Graph n) : Prop :=
  ∀ G : Graph n, Simple G → ∃ i, Iso G (r i)

theorem extend_covered {n s u : Nat} {r : Fin (s+1) → Graph n} {r' : Fin (u+1) → Graph (n+1)}
    (small : Covered r) (next : ∀ i a, ∃ j, Iso (extend (r i) a) (r' j)) : Covered r' := by
  intro G hG
  let H : Graph n := fun x y => G x.castSucc y.castSucc
  obtain ⟨i, p, hp⟩ := small H ⟨fun x => hG.1 x.castSucc, fun x y => hG.2 x.castSucc y.castSucc⟩
  let a : Fin n → Bool := fun x => G (p.symm x).castSucc (Fin.last n)
  obtain ⟨j, q, hq⟩ := next i a
  refine ⟨j, (extendPerm p).trans q, ?_⟩
  intro x y
  change G x y = r' j (q (extendPerm p x)) (q (extendPerm p y))
  rw [← hq]
  induction x using Fin.lastCases with
  | last =>
    induction y using Fin.lastCases with
    | last => simpa [extendPerm, extend] using hG.1 (Fin.last n)
    | cast y => simpa [extendPerm, extend, a] using hG.2 (Fin.last n) y.castSucc
  | cast x =>
    induction y using Fin.lastCases with
    | last => simp [extendPerm, extend, a]
    | cast y => simpa [extendPerm, extend] using hp x y

def witnessText := include_str "../generated/cover.txt"
def rows : Array (Array Nat) := ((witnessText.splitOn "\n").toArray).map fun line =>
  (Hosts.naturals line).getD #[]
def representatives (n : Nat) : Array Nat := rows[if n == 0 then 0 else 2*n-1]!
def row (n s : Nat) (j : Fin (s+1)) : Graph n := graph n (representatives n)[j.val]!
def bits {n : Nat} (a : Fin n → Bool) : Nat :=
  (List.finRange n).foldl (fun m i => if a i then m ||| (1 <<< i.val) else m) 0
def witness {n s : Nat} (i : Fin (s+1)) (a : Fin n → Bool) : Nat :=
  (rows[2*n+2]!)[i.val*2^n + bits a]!
def target (u w : Nat) : Fin (u+1) := Fin.ofNat _ (w >>> 24)
def image (n w : Nat) (i : Fin (n+1)) : Fin (n+1) :=
  Fin.ofNat _ ((w >>> (3*i.val)) &&& 7)

def tableOK (n s u : Nat) : Prop :=
  ∀ (i : Fin (s+1)) (a : Fin n → Bool),
    let w := witness i a
    (∀ x y, image n w x = image n w y → x = y) ∧
    (∀ x y, extend (row n s i) a x y = row (n+1) u (target u w) (image n w x) (image n w y))

instance (n s u : Nat) : Decidable (tableOK n s u) := by unfold tableOK; infer_instance

theorem table_step {n s u : Nat} (small : Covered (row n s)) (ok : tableOK n s u) :
    Covered (row (n+1) u) := by
  apply extend_covered small
  intro i a
  let w := witness i a
  have hi : Function.Injective (image n w) := fun x y h => (ok i a).1 x y h
  exact ⟨target u w, Equiv.ofBijective _ ⟨hi, Finite.surjective_of_injective hi⟩, (ok i a).2⟩

set_option maxHeartbeats 0 in
/-- The row sizes are 1, 1, 2, 4, 11, 34, 156, 1044 and 12346. -/
theorem all_eight : Covered (row 8 12345) := by
  have z : Covered (row 0 0) := by
    intro G _
    exact ⟨0, Equiv.refl _, fun i => Fin.elim0 i⟩
  have a := table_step z (show tableOK 0 0 0 by native_decide)
  have b := table_step a (show tableOK 1 0 1 by native_decide)
  have c := table_step b (show tableOK 2 1 3 by native_decide)
  have d := table_step c (show tableOK 3 3 10 by native_decide)
  have e := table_step d (show tableOK 4 10 33 by native_decide)
  have f := table_step e (show tableOK 5 33 155 by native_decide)
  have g := table_step f (show tableOK 6 155 1043 by native_decide)
  exact table_step g (show tableOK 7 1043 12345 by native_decide)

end C89d.Cover
