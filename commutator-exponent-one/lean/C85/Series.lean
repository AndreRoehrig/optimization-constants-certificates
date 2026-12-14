module

public import Mathlib.Tactic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Normed.Algebra.Basic

/-! Formal algebra for the singular differential equation. -/
@[expose] public section
noncomputable section
open Finset PowerSeries
namespace C85
variable {A : Type} [Ring A] [Algebra ℂ A]

omit [Algebra ℂ A] in
theorem mul_coeff (f g : A⟦X⟧) (m : ℕ) :
    coeff m (f*g) = ∑ i : Fin (m+1), coeff i.val f * coeff (m-i.val) g := by
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,← Fin.sum_univ_eq_sum_range]

omit [Algebra ℂ A] in
theorem coeff_mul0 (f g : A⟦X⟧) : coeff 0 (f*g) = coeff 0 f * coeff 0 g := by
  simp [mul_coeff]

omit [Algebra ℂ A] in
theorem coeff_tail (f g : A⟦X⟧) (m : ℕ) :
    coeff m (f*g) = (∑ i : Fin m, coeff i.val f * coeff (m-i.val) g) +
      coeff m f * coeff 0 g := by
  rw [mul_coeff,Fin.sum_univ_castSucc]
  simp

omit [Algebra ℂ A] in
theorem xsucc (f : A⟦X⟧) (m : ℕ) : coeff (m+1) (f*X) = coeff m f := by
  simp

def E (t : ℝ) (f : A⟦X⟧) : A⟦X⟧ :=
  PowerSeries.mk fun m => ((m:ℂ)*t) • coeff m f

def deriv (t : ℝ) (f : A⟦X⟧) : A⟦X⟧ := E t f * X^2

theorem deriv_add (t : ℝ) (f g : A⟦X⟧) :
    deriv t (f+g) = deriv t f + deriv t g := by
  have he : E t (f+g) = E t f + E t g := by
    apply PowerSeries.ext
    intro m; simp [E, smul_add]
  rw [deriv,he,add_mul]; rfl

theorem deriv_mul (t : ℝ) (f g : A⟦X⟧) :
    deriv t (f*g) = deriv t f * g + f * deriv t g := by
  have he : E t (f*g) = E t f * g + f * E t g := by
    apply PowerSeries.ext
    intro m
    simp only [E,coeff_mk,map_add,coeff_mul,Finset.smul_sum,← sum_add_distrib]
    apply sum_congr rfl
    rintro ⟨i,j⟩ hij
    have eq : i+j = m := mem_antidiagonal.mp hij
    dsimp only
    rw [← eq, Nat.cast_add,add_mul,add_smul,Algebra.smul_mul_assoc,Algebra.mul_smul_comm]
  simp only [deriv,he,add_mul,mul_assoc,(commute_X_pow g 2).eq]

def pencil (u v : A) := C u + C v * X
def Reduces (u v : A) (t : ℝ) (g l : A⟦X⟧) : Prop :=
  pencil u v * g = g * (C u + l * X) + deriv t g

omit [Algebra ℂ A] in
theorem pencil_left (u v : A) (g : A⟦X⟧) (m : ℕ) :
    coeff (m+1) (pencil u v * g) = u * coeff (m+1) g + v * coeff m g := by
  rw [pencil,add_mul,mul_assoc,← (commute_X g).eq,← mul_assoc,map_add,xsucc,coeff_C_mul,coeff_C_mul]

theorem deriv_succ (t : ℝ) (g : A⟦X⟧) (m : ℕ) :
    coeff (m+1) (deriv t g) = (((m-1:ℕ):ℂ) * t) • coeff (m-1) g := by
  cases m with
  | zero => simp [deriv,pow_two,← mul_assoc]
  | succ m => rw [deriv,show m+1+1 = m+2 by rfl,coeff_mul_X_pow]; simp [E]

theorem red_of (u v : A) (t : ℝ) (g l : A⟦X⟧) (h0 : coeff 0 g = 1)
    (h : ∀ m : ℕ,
      u * coeff (m+1) g - coeff (m+1) g * u + v * coeff m g -
      (((m-1:ℕ):ℂ) * t) • coeff (m-1) g =
      ∑ i : Fin (m+1), coeff i.val g * coeff (m-i.val) l) :
    Reduces u v t g l := by
  apply PowerSeries.ext
  intro m
  cases m with
  | zero =>
    simp only [pencil,map_add,coeff_mul0,coeff_zero_C,coeff_X,h0,deriv,
      coeff_X_pow, Nat.zero_ne_one,ite_false,mul_zero,one_mul,mul_one,add_zero]
    simp
  | succ m =>
    rw [pencil_left,map_add,mul_add,← mul_assoc,map_add,coeff_mul_C,xsucc,mul_coeff,
        deriv_succ,← h m]
    abel

def divideAux (f g : A⟦X⟧) (m : ℕ) : A :=
  coeff m f - ∑ i : Fin m, divideAux f g i.val * coeff (m-i.val) g
termination_by m
decreasing_by exact i.isLt

def divide (f g : A⟦X⟧) := PowerSeries.mk (divideAux f g)

omit [Algebra ℂ A] in
theorem divide_eq (f g : A⟦X⟧) (hg : coeff 0 g = 1) : divide f g * g = f := by
  apply PowerSeries.ext
  intro m
  rw [coeff_tail,hg,mul_one]
  simp only [divide,coeff_mk]
  rw [divideAux.eq_1 f g m]
  abel

omit [Algebra ℂ A] in
theorem cancel_right {g f h : A⟦X⟧} (hg : coeff 0 g = 1) (he : f*g = h*g) : f = h := by
  apply PowerSeries.ext
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have e := congrArg (coeff m) he
    rw [coeff_tail,coeff_tail,hg,mul_one,mul_one] at e
    have eq : (∑ i : Fin m, coeff i.val f * coeff (m-i.val) g) =
        ∑ i : Fin m, coeff i.val h * coeff (m-i.val) g :=
      sum_congr rfl fun i _ => by rw [ih _ i.isLt]
    rw [eq] at e
    exact add_left_cancel e


theorem gauge {u v w : A} {t : ℝ} {g l h k : A⟦X⟧}
    (hg : Reduces u v t g l) (hh : Reduces u w t h k)
    (hh0 : coeff 0 h = 1) (r : A⟦X⟧)
    (hr : (C u + l * X + X^2) * r = r * (C u + k * X) + deriv t r) :
    let f := divide (g*r) h
    (pencil u v + X^2)*f = f * pencil u w + deriv t f := by
  intro f
  have hf : f*h = g*r := divide_eq _ _ hh0
  have he : (pencil u v + X^2) * (g*r) = g*r * (C u + k*X) + deriv t (g*r) := by
    unfold Reduces at hg
    rw [← mul_assoc,add_mul,hg,← (commute_X_pow g 2).eq,deriv_mul]
    have ee := congrArg (g * ·) hr
    simp only [add_mul,mul_add,mul_assoc] at ee ⊢
    abel_nf at ee ⊢
    grind
  rw [← hf,deriv_mul] at he
  unfold Reduces at hh
  apply cancel_right hh0
  rw [mul_assoc _ f h,he,add_mul (f * pencil u w),mul_assoc f (pencil u w),hh]
  simp only [mul_assoc,mul_add]
  abel

end C85
