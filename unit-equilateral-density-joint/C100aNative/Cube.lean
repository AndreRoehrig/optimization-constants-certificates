module

public import Std

@[expose] public section

/-!
A sparse Boolean polynomial is a tree. A fork represents the sum of the
left branch and the first variable times the right branch. Both branches
use the remaining variables. Coefficients are arbitrary-precision integers.
-/
namespace C100a

abbrev Bits := Nat → Bool
def tail (x : Bits) : Bits := fun i => x (i+1)
def hit (x : Bits) (s : List Nat) : Bool := s.all x

inductive Poly where
  | const (c : Int)
  | fork (p q : Poly)
deriving Inhabited

namespace Poly

def val (x : Bits) : Poly → Int
  | const c => c
  | fork p q => p.val (tail x) + if x 0 then q.val (tail x) else 0

def bump (c : Int) : Poly → Poly
  | const b => const (c+b)
  | fork p q => fork (p.bump c) q

def plus : Poly → Poly → Poly
  | const c, q => if c == 0 then q else q.bump c
  | p, const c => if c == 0 then p else p.bump c
  | fork p q, fork a b => fork (plus p a) (plus q b)

theorem val_bump (p : Poly) (c : Int) (x : Bits) :
    (p.bump c).val x = c + p.val x := by
  induction p generalizing x with
  | const => rfl
  | fork p q ih _ => simp only [val, bump, ih, Int.add_assoc]

theorem val_plus (p r : Poly) (x : Bits) : (p.plus r).val x = p.val x + r.val x := by
  induction p generalizing r x with
  | const c =>
    by_cases h : c = 0 <;> simp [plus, val_bump, val, h]
  | fork p q hp hq =>
    cases r with
    | const c => by_cases h : c = 0 <;> simp [plus, val_bump, val, h, Int.add_comm]
    | fork a b =>
      cases h : x 0 <;> simp only [plus, val, hp, hq, h, Bool.false_eq_true, ↓reduceIte] <;> omega

def timesBit : Nat → Poly → Poly
  | 0, const c => fork (const 0) (const c)
  | 0, fork p q => fork (const 0) (p.plus q)
  | i+1, const c => if c == 0 then const 0 else fork (timesBit i (const c)) (const 0)
  | i+1, fork p q => fork (timesBit i p) (timesBit i q)

theorem val_timesBit (i : Nat) (p : Poly) (x : Bits) :
    (p.timesBit i).val x = if x i then p.val x else 0 := by
  induction i generalizing p x with
  | zero =>
    cases p <;> cases h : x 0 <;> simp [timesBit, val, val_plus, h]
  | succ i ih =>
    cases p with
    | const c =>
      by_cases hc : c = 0 <;> simp [timesBit, val, ih, tail, hc] <;> rfl
    | fork p q =>
      simp only [timesBit, val, ih, show tail x i = x (i+1) from rfl]
      cases h : x (i+1) <;> simp

def mono (c : Int) (s : List Nat) : Poly := s.foldr (fun i p => p.timesBit i) (const c)

theorem val_mono (c : Int) (s : List Nat) (x : Bits) :
    (mono c s).val x = if hit x s then c else 0 := by
  induction s with
  | nil => simp [mono, hit, val]
  | cons i s ih =>
    simp only [mono, List.foldr_cons, val_timesBit, hit, List.all_cons, Bool.and_eq_true] at *
    rw [ih]
    split <;> simp_all

/-- Splitting at a fork exhausts the two restrictions of the polynomial.
Running out of depth fails conservatively. -/
def check (bound : Int) : Nat → Poly → Bool
  | _, const c => decide (c ≤ bound)
  | 0, fork _ _ => false
  | n+1, fork p q => check bound n p && check bound n (p.plus q)

theorem check_sound {n : Nat} {p : Poly} {bound : Int}
    (ok : p.check bound n = true) (x : Bits) : p.val x ≤ bound := by
  induction n generalizing p x with
  | zero => cases p <;> simp_all [check, val]
  | succ n ih =>
    cases p with
    | const c => simpa [check, val] using ok
    | fork p q =>
      simp only [check, Bool.and_eq_true] at ok
      cases h : x 0
      · simpa [val, h] using ih ok.1 (tail x)
      · simpa [val, h, val_plus] using ih ok.2 (tail x)

end Poly
end C100a
