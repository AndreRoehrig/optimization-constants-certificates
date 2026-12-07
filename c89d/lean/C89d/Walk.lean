import C89d.Words
import Batteries.Data.List.Scan
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.OfFn

namespace C89d.Walk
open scoped BigOperators
open Flag Direct Cover
abbrev Perm := Equiv.Perm (Fin 8)

/-- Cache each permutation on eight points so traversing 40320 successive
orders never builds a 40320-deep composition of functions. -/
def repack (p : Perm) : Perm where
  toFun := (Vector.ofFn fun i => p i).get
  invFun := (Vector.ofFn fun i => p.symm i).get
  left_inv := by intro i; simp [Vector.get]
  right_inv := by intro i; simp [Vector.get]

def advance (p : Perm) (i : Nat) : Perm := repack ((adjacent i).trans p)
theorem advance_apply (p : Perm) (i : Nat) (j : Fin 8) : advance p i j = p (adjacent i j) := by
  simp [advance,repack,Vector.get]

def traversal : List Perm := moves.scanl advance (Equiv.refl _)
def key (p : Perm) : Nat :=
  (List.finRange 8).foldl (fun a i => a ||| ((p i).val <<< (3*i.val))) 0
def keys := traversal.toArray
def inverseKeys : Std.HashMap Nat Nat := Id.run do
  let mut lookup := {}
  for i in [:keys.size] do lookup := lookup.insert (key keys[i]!) i
  return lookup

set_option maxHeartbeats 0 in
theorem traversal_length : traversal.length = 40320 := by native_decide

def memberAt (i : Fin traversal.length) : Perm := keys[i.val]!

set_option maxHeartbeats 0 in
theorem unique_index : ∀ i : Fin traversal.length,
    inverseKeys[(key (memberAt i))]? = some i.val := by native_decide

noncomputable def allOrders : Fin traversal.length ≃ Perm := Equiv.ofBijective memberAt
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro a b h
    have h' := congrArg (fun p => inverseKeys[key p]?) h
    dsimp only at h'
    rw [unique_index,unique_index] at h'
    exact Fin.ext (Option.some.inj h'), by
    rw [Fintype.card_fin,traversal_length,Fintype.card_perm,Fintype.card_fin]; decide⟩)

theorem list_total (q : Perm → ℤ) : (traversal.map q).sum = ∑ p, q p := by
  classical
  calc
    _ = (List.ofFn (fun i : Fin traversal.length => q (memberAt i))).sum := by
      congr 1
      rw [← List.ofFn_getElem_eq_map traversal q]
      apply congrArg List.ofFn; funext i
      simp [memberAt,keys]
    _ = ∑ i, q (allOrders i) := by rw [List.sum_ofFn]; rfl
    _ = _ := Equiv.sum_comp allOrders q

def addNext (f : Word → ℤ) (s : Word × ℤ) (i : Nat) : Word × ℤ :=
  let w := Direct.swap s.1 i
  (w,s.2+f w)

theorem sum_acc (f : Word → ℤ) (m : List Nat) (w : Word) (a b : ℤ) :
    (m.foldl (addNext f) (w,a+b)).2 = a + (m.foldl (addNext f) (w,b)).2 := by
  induction m generalizing w a b with
  | nil => rfl
  | cons i m ih =>
    simp only [List.foldl_cons,addNext,add_assoc]
    exact ih _ _ _

theorem sweep_cons (f : Word → ℤ) (m : List Nat) (w : Word) (i : Nat) :
    sweep f (i::m) w = f w + sweep f m (Direct.swap w i) := by
  exact sum_acc f m _ _ _

theorem sweep_list (f : Graph 8 → ℤ) (m : List Nat) (G : Graph 8)
    (p : Perm) (w : Word) (hw : readWord w = restrict G p) :
    sweep (fun z => f (readWord z)) m w =
      ((m.scanl advance p).map (fun q : Perm => f (restrict G q))).sum := by
  induction m generalizing p w with
  | nil => simp [sweep,List.scanl_nil,hw]
  | cons i m ih =>
    have h : readWord (Direct.swap w i) = restrict G (advance p i) := by
      rw [read_swap,hw]; funext a b; simp only [restrict,advance_apply]
    rw [sweep_cons,ih _ _ h,List.scanl_cons]; simp [hw]

theorem checked_symm (f : Graph 8 → ℤ) (w : Word) :
    sweep (fun z => f (readWord z)) moves w = symm f (readWord w) :=
  (sweep_list f moves (readWord w) (Equiv.refl _) w rfl).trans (list_total _)

theorem ordered_expectation {V : Type*} [Fintype V] {c : V → V → Bool} (hs : ∀ i j, c i j = c j i)
    {w : V → ℝ} (hw : Nonneg w) (q : Word → ℤ) (checked : ∀ i : Fin 12346,
       0 ≤ sweep q moves (BitVec.ofNat 28 (representatives 8)[i.val]!)) :
    0 ≤ sample w (fun v : Fin 8 → V => (q (pack (host c v)) : ℝ)) := by
  apply expectation_of_host_slacks hs hw (fun G => q (pack G))
  intro i
  rw [show row 8 12345 i = readWord (BitVec.ofNat 28 (representatives 8)[i.val]!) from
      funext fun a => funext fun b => representative_word i a b, ← checked_symm]
  simpa only [pack_read] using checked i

end C89d.Walk
