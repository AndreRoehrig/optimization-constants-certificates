module

public import C100aNative.Check

@[expose] public section

/-!
The truth table of a nonnegative local charge has two uses. Adding it to
the polynomial gives a separable upper envelope. Evaluating only as many
charges as needed recovers the sharp bound at exceptional assignments.
-/
namespace C100a

def skip (n : Nat) (x : Bits) : Bits := fun i => x (i+n)

namespace Poly

def neg : Poly → Poly
  | const c => const (-c)
  | fork p q => fork p.neg q.neg

theorem val_neg (p : Poly) (x : Bits) : p.neg.val x = -p.val x := by
  induction p generalizing x with
  | const c => rfl
  | fork p q hp hq => cases h : x 0 <;> simp [neg,val,h,hp,hq] <;> omega

def shrink : Poly → Poly
  | const c => const c
  | fork p q =>
    match shrink p, shrink q with
    | const c, const 0 => const c
    | a,b => fork a b

theorem val_shrink (p : Poly) (x : Bits) : p.shrink.val x = p.val x := by
  induction p generalizing x with
  | const => rfl
  | fork p q hp hq =>
    rw [shrink,val,← hp,← hq]
    split <;> simp_all only [val,ite_self,Int.add_zero]

/-- Separate a suffix. Any mixed term survives on the left. The later
depth check will reject such a term if its coefficient has not vanished. -/
def peel : Nat → Poly → Poly × Poly
  | 0, p => (const 0,p)
  | _+1, const c => (const c,const 0)
  | n+1, fork p q =>
    let a := peel n p
    (fork a.1 q,a.2)

theorem val_peel (n : Nat) (p : Poly) (x : Bits) :
    p.val x = (peel n p).1.val x + (peel n p).2.val (skip n x) := by
  induction n generalizing p x with
  | zero => simp [peel,val,show skip 0 x = x from rfl]
  | succ n ih =>
    cases p with
    | const c => simp [peel,val]
    | fork p q =>
      simp only [peel,val]
      rw [ih p (tail x)]
      have h : skip n (tail x) = skip (n+1) x := by
        funext i; simp [skip,tail,Nat.add_assoc]
      rw [h]
      omega

end Poly

namespace Joint

def unitCost : Int := 1070290746157340993831293558122

inductive Gate where
  | endp (a : Nat)
  | ask (i : Nat) (no yes : Gate)
deriving Inhabited

namespace Gate

def lookup (x : Bits) : Gate → Nat
  | endp a => a
  | ask i a b => if x i then lookup x b else lookup x a

def fits (width : Nat) : Gate → Bool
  | endp _ => true
  | ask i a b => i < width && fits width a && fits width b

def poly : Gate → Poly
  | endp a => .const (unitCost * (a:Int))
  | ask i a b =>
    let p := a.poly
    p.plus ((b.poly.plus p.neg).timesBit i)

theorem poly_spec (g : Gate) (x : Bits) :
    g.poly.val x = unitCost * (g.lookup x : Int) := by
  induction g with
  | endp => rfl
  | ask i p q hp hq =>
    cases h : x i <;> simp [poly,lookup,Poly.val_plus,Poly.val_timesBit,
      Poly.val_neg,h,hp,hq] <;> omega

theorem agrees {w : Nat} {g : Gate} (h : g.fits w = true)
    {x y : Bits} (e : ∀ i, i < w → x i = y i) : g.lookup x = g.lookup y := by
  induction g with
  | endp => rfl
  | ask i a b ha hb =>
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [lookup,lookup,e _ h.1.1,ha h.1.2,hb h.2]

end Gate

def digit (b : Bool) := if b then 1 else 0
def pack : Nat → Nat → Bits → Nat
  | 0, u, _ => u
  | n+1,u,x => pack n (2*u + digit (x 0)) (tail x)

theorem pack_high (n u : Nat) (x : Bits) (j : Nat) :
    (pack n u x).testBit (j+n) = u.testBit j := by
  induction n generalizing u x j with
  | zero => rfl
  | succ n ih =>
    rw [pack, show j+(n+1) = j+1+n by omega, ih, Nat.testBit_add_one]
    have h : (2*u+digit (x 0))/2 = u := by unfold digit; split <;> omega
    rw [h]

def read (w word : Nat) : Bits := fun i => word.testBit (w-1-i)

theorem pack_bits (w u : Nat) (x : Bits) (i : Nat) (hi : i < w) :
    read w (pack w u x) i = x i := by
  induction w generalizing u x i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [read,pack,show n+1-1-0 = 0+n by omega,pack_high]
      cases h : x 0 <;> simp [digit,Nat.testBit_eq_decide_div_mod_eq] <;> omega
    | succ i =>
      have e := ih (2*u + digit (x 0)) (tail x) i (by omega)
      rw [read,pack,show n+1-1-(i+1) = n-1-i by omega]
      exact e

def total (gs : List Gate) (x : Bits) := (gs.map (Gate.lookup x)).sum

def collect (x : Bits) : List Gate → Nat → Nat
  | [],_ => 0
  | g::gs,k =>
    let t := g.lookup x
    if t ≥ k then t else t + collect x gs (k-t)

theorem collect_le (gs : List Gate) (x : Bits) (k : Nat) :
    collect x gs k ≤ total gs x := by
  induction gs generalizing k with
  | nil => simp [collect,total]
  | cons g gs ih =>
    rw [collect,show total (g::gs) x = g.lookup x + total gs x from rfl]
    split
    · omega
    · exact Nat.add_le_add_left (ih _) _

theorem from_pack {gs : List Gate} {w : Nat} (h : gs.all (Gate.fits w) = true)
    (x : Bits) (k : Nat) :
    collect (read w (pack w 0 x)) gs k ≤ total gs x := by
  have he : gs.map (Gate.lookup (read w (pack w 0 x))) = gs.map (Gate.lookup x) := by
    apply List.map_congr_left
    intro g hg
    exact Gate.agrees (List.all_eq_true.mp h _ hg) (pack_bits _ _ _)
  have e := collect_le gs (read w (pack w 0 x)) k
  unfold total at *
  rwa [he] at e

def addFees (p : Poly) (gs : List Gate) :=
  gs.foldl (fun t g => t.plus g.poly) p

theorem fees_spec (p : Poly) (gs : List Gate) (x : Bits) :
    (addFees p gs).val x = p.val x + unitCost * (total gs x : Int) := by
  induction gs generalizing p with
  | nil => simp [addFees,total]
  | cons g gs ih =>
    change (addFees (p.plus g.poly) gs).val x = _
    rw [ih,Poly.val_plus,Gate.poly_spec,
      show total (g::gs) x = g.lookup x + total gs x from rfl, Int.natCast_add, Int.mul_add]
    omega

end Joint
end C100a

