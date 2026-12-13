module

public import JointNative.Bridge

@[expose] public section

namespace C100a.Joint

/-- A leaf is an exact value. The cached vertex bounds will be justified
for every path by the construction theorem below. -/
inductive Tree where
  | tip (z : Int)
  | node (peak : Int) (zero one : Tree)
deriving Inhabited

namespace Tree

def hi : Tree → Int
  | tip t => t
  | node t _ _ => t

def fork (p q : Tree) := node (max p.hi q.hi) p q

/-- The path has the stipulated length, every pruning bound on the path is
valid, and the leaf has the stated value. -/
def holds : Tree → Nat → Bits → Int → Prop
  | tip z,0,_,v => v = z
  | node b p q,n+1,x,v => v ≤ b ∧
      (if x 0 then q.holds n (tail x) v else p.holds n (tail x) v)
  | _,_,_,_ => False

theorem bound {t : Tree} {n : Nat} {x : Bits} {z : Int}
    (h : t.holds n x z) : z ≤ t.hi := by
  cases t <;> cases n <;> simp [holds,hi] at * <;> omega

theorem fork_ok {p q : Tree} {n : Nat} {x : Bits} {z : Int}
    (h : if x 0 then q.holds n (tail x) z else p.holds n (tail x) z) :
    (fork p q).holds (n+1) x z := by
  refine ⟨?_,h⟩
  split at h
  · exact Int.le_trans (bound h) (Int.le_max_right ..)
  · exact Int.le_trans (bound h) (Int.le_max_left ..)

def flat : Nat → Int → Tree
  | 0,c => tip c
  | n+1,c => let t := flat n c; fork t t

theorem flat_ok (n : Nat) (c : Int) (x : Bits) : (flat n c).holds n x c := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [flat]
    apply fork_ok
    split <;> exact ih _

def build : Nat → Poly → Option Tree
  | n,.const c => some (flat n c)
  | 0,.fork .. => none
  | n+1,.fork p q => do
    let a ← build n p
    let b ← build n (p.plus q)
    return fork a b

theorem build_ok {n : Nat} {p : Poly} {t : Tree} (e : build n p = some t) (x : Bits) :
    t.holds n x (p.val x) := by
  induction n generalizing p t x with
  | zero =>
    cases p with
    | const c => simp only [build,Option.some.injEq] at e; subst t; exact flat_ok _ _ _
    | fork => contradiction
  | succ n ih =>
    cases p with
    | const c => simp only [build,Option.some.injEq] at e; subst t; exact flat_ok _ _ _
    | fork p q =>
      cases h₀ : build n p with
      | none => simp [build,h₀] at e
      | some a =>
        cases h₁ : build n (p.plus q) with
        | none => simp [build,h₀,h₁] at e
        | some b =>
          simp [build,h₀,h₁] at e
          subst t
          apply fork_ok
          cases h : x 0
          · simpa [Poly.val,h] using ih h₀ (tail x)
          · simpa [Poly.val,h,Poly.val_plus] using ih h₁ (tail x)

end Tree

structure Goal where
  cap : Int
  width : Nat
  fees : List Gate
deriving Inhabited

namespace Goal
open Tree

def credit (g : Goal) (a : Nat) (val : Int) : Int :=
  unitCost * (collect (read g.width a) g.fees ((val - g.cap)/unitCost+1).toNat : Int)

def accepts (g : Goal) (a : Nat) (v : Int) : Bool :=
  decide (v ≤ g.cap + g.credit a v)

theorem accepts_ok {g : Goal} {v : Int} {a : Nat} (h : g.accepts a v = true) :
    v ≤ g.cap + g.credit a v := of_decide_eq_true h

theorem cheap (g : Goal) (a : Nat) {v : Int} (h : v ≤ g.cap) : g.accepts a v = true := by
  have he : 0 ≤ g.credit a v := Int.mul_nonneg (by decide : 0 ≤ unitCost) (Int.natCast_nonneg _)
  exact decide_eq_true (by omega : v ≤ g.cap + g.credit a v)

def right (g : Goal) (a : Int) (word : Nat) (b : Tree) : Bool :=
  if a+b.hi ≤ g.cap then true
  else match b with
  | .tip v => g.accepts word (a+v)
  | .node _ r s => g.right a (2*word) r && g.right a (2*word+1) s

def both (g : Goal) (word : Nat) (b : Tree) (a : Tree) : Bool :=
  if a.hi+b.hi ≤ g.cap then true
  else match a with
  | .tip v => g.right v word b
  | .node _ p q => g.both (2*word) b p && g.both (2*word+1) b q

theorem right_ok {g : Goal} {a v : Int} {word n : Nat} {b : Tree} {x : Bits}
    (ok : g.right a word b = true) (hb : b.holds n x v) :
    g.accepts (pack n word x) (a+v) = true := by
  induction b generalizing x word n with
  | tip z =>
    cases n with
    | zero =>
      change v = z at hb
      subst v
      rw [right] at ok
      split at ok
      · apply cheap; assumption
      · exact ok
    | succ => contradiction
  | node m p q ihp ihq =>
    have h := bound hb
    rw [right] at ok
    split at ok
    · apply cheap; omega
    · obtain ⟨l,r⟩ := (Bool.and_eq_true _ _).mp ok
      cases n with
      | zero => contradiction
      | succ n =>
        rw [holds] at hb
        rw [pack]
        cases e : x 0 <;> simp [digit,e] at hb ⊢
        · exact ihp l hb.2
        · exact ihq r hb.2

theorem both_ok {g : Goal} {word m n : Nat} {a b : Tree} {x : Bits} {u v : Int}
    (ok : g.both word b a = true) (ha : a.holds m x u) (hb : b.holds n (skip m x) v) :
    g.accepts (pack (m+n) word x) (u+v) = true := by
  induction a generalizing m word x with
  | tip z =>
    cases m with
    | zero =>
      change u = z at ha
      subst u
      rw [both] at ok
      rw [Nat.zero_add]
      split at ok
      · apply cheap; have := bound hb; simp only [hi] at *; omega
      · exact right_ok ok hb
    | succ => contradiction
  | node h p q ihp ihq =>
    have hu := bound ha
    have hv := bound hb
    rw [both] at ok
    split at ok
    · apply cheap; omega
    · obtain ⟨l,r⟩ := (Bool.and_eq_true _ _).mp ok
      cases m with
      | zero => contradiction
      | succ m =>
        have e : skip (m+1) x = skip m (tail x) := by funext i; simp [skip,tail,Nat.add_assoc]
        rw [e] at hb
        rw [holds] at ha
        rw [Nat.succ_add,pack]
        cases f : x 0 <;> simp [digit,f] at ha ⊢
        · exact ihp l ha.2 hb
        · exact ihq r ha.2 hb

/-- First condition on the common sites. Then bound pairs of branches of
the two one-sided polynomials. -/
def scan (g : Goal) (wing : Nat) : Nat → Nat → Poly → Bool
  | 0,word,p =>
    let sides := Poly.peel wing p
    match build wing sides.1, build wing sides.2 with
    | some a, some b => g.both word b a
    | _,_ => false
  | n+1,word,.fork p q =>
    g.scan wing n (2*word) p && g.scan wing n (2*word+1) (p.plus q)
  | _+1,_,.const c => decide (c ≤ g.cap)

theorem scan_ok {g : Goal} {wing n word : Nat} {p : Poly}
    (ok : g.scan wing n word p = true) (x : Bits) :
    g.accepts (pack (n+(wing+wing)) word x) (p.val x) = true := by
  induction n generalizing word p x with
  | zero =>
    rw [scan] at ok
    split at ok
    · rename_i a b ha hb
      rw [Nat.zero_add,Poly.val_peel wing p x]
      exact both_ok ok (build_ok ha x) (build_ok hb _)
    · contradiction
  | succ n ih =>
    cases p with
    | const c =>
      rw [scan] at ok
      exact cheap _ _ (of_decide_eq_true ok : c ≤ g.cap)
    | fork p q =>
      rw [scan,Bool.and_eq_true] at ok
      rw [Nat.succ_add,pack]
      cases e : x 0
      · simpa [Poly.val,e,digit] using ih ok.1 (tail x)
      · simpa [Poly.val,e,digit,Poly.val_plus] using ih ok.2 (tail x)

def check (g : Goal) (shared wing : Nat) (p : Poly) : Bool :=
  g.width == shared+(wing+wing) && g.fees.all (Gate.fits g.width) &&
    g.scan wing shared 0 (addFees p g.fees).shrink

theorem check_sound {g : Goal} {shared wing : Nat} {p : Poly}
    (ok : g.check shared wing p = true) (x : Bits) : p.val x ≤ g.cap := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  have h := accepts_ok (scan_ok ok.2 x)
  rw [Poly.val_shrink,fees_spec,← ok.1.1] at h
  unfold credit at h
  have h₁ := from_pack ok.1.2 x
  have e (k : Nat) := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (h₁ k))
    (by decide : 0 ≤ unitCost)
  generalize ((p.val x + unitCost * (total g.fees x : Int) - g.cap)/unitCost+1).toNat = k at h
  have h₂ := e k
  omega

end Goal
end C100a.Joint

