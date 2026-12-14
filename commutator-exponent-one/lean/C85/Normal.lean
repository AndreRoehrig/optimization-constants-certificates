module

public import Mathlib.Tactic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Diagonal reduction of a finite real matrix pencil, coefficient by coefficient. -/
@[expose] public section
noncomputable section
open Finset
namespace C85
variable {I : Type} [DecidableEq I]

abbrev Mat (I : Type) := I → I → ℝ
def idMat (I : Type) [DecidableEq I] : Mat I := fun x y => if x = y then 1 else 0

/-- The linear map B acts on the rows of a matrix. -/
def normal (a : I → ℝ) (t : ℝ) (B : Mat I → Mat I) : ℕ → Mat I
  | 0 => idMat I
  | m+1 => fun x y =>
      (B (normal a t B m) x y -
       ((m-1 : ℕ) : ℝ) * t * normal a t B (m-1) x y -
       ∑ i : Fin m, normal a t B (i.val+1) x y *
          B (normal a t B (m-1-i.val)) y y) / (a y - a x)
termination_by m => m
decreasing_by all_goals omega

def diagC (a : I → ℝ) (t : ℝ) (B : Mat I → Mat I) (m : ℕ) (y : I) :=
  B (normal a t B m) y y

@[simp] theorem normal_zero (a : I → ℝ) (t : ℝ) (B : Mat I → Mat I) :
    normal a t B 0 = idMat I := by rw [normal]

@[simp] theorem normal_diag (a : I → ℝ) (t : ℝ) (B : Mat I → Mat I) (m : ℕ) (y : I) :
    normal a t B (m+1) y y = 0 := by rw [normal]; simp

theorem normal_eq (a : I → ℝ) (ha : Function.Injective a) (t : ℝ) (B : Mat I → Mat I)
    (m : ℕ) (x y : I) :
    (a x - a y) * normal a t B (m+1) x y + B (normal a t B m) x y -
    ((m-1 : ℕ) : ℝ) * t * normal a t B (m-1) x y =
    ∑ i : Fin (m+1), normal a t B i.val x y * diagC a t B (m-i.val) y := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, Nat.sub_zero, normal_zero, idMat, diagC]
  by_cases h : x = y
  · subst y
    simp
    rcases m with _|⟨_|m⟩
    · simp
    · simp
    · simp
  · have hne : a y - a x ≠ 0 := sub_ne_zero.mpr (ha.ne (Ne.symm h))
    rw [normal]
    simp only [ite_eq_right h, zero_mul, zero_add, Nat.sub_sub, Nat.one_add]
    rw [← neg_sub (a y) (a x), neg_mul, mul_div_cancel₀ _ hne]
    ring


def grow (C : ℝ) (m : ℕ) : ℝ := C^m * catalan m
@[simp] theorem grow_zero (C : ℝ) : grow C 0 = 1 := by simp [grow, catalan_zero]
theorem grow_nn {C : ℝ} (hc : 0 ≤ C) (m : ℕ) : 0 ≤ grow C m := by unfold grow; positivity

theorem grow_succ (C : ℝ) (m : ℕ) :
    grow C (m+1) = C * (grow C m +
      ∑ i : Fin m, grow C (i.val+1) * grow C (m-1-i.val)) := by
  unfold grow
  rw [catalan_succ, Fin.sum_univ_succ, Nat.cast_add, Nat.cast_sum, pow_succ]
  simp only [Fin.val_zero, Fin.val_succ, catalan_zero, one_mul, Nat.sub_zero]
  rw [mul_add, mul_add, mul_sum, mul_sum]
  congr 1
  · ring
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_mul, show m-(i.val+1) = m-1-i.val by omega]
  conv_lhs => lhs; lhs; rw [show m = i.val+1 + (m-1-i.val) by omega, pow_add]
  ring

theorem grow_mono {C : ℝ} (hc : 1 ≤ C) : Monotone (grow C) := by
  have h0 := zero_le_one.trans hc
  apply monotone_nat_of_le_succ
  intro m
  rw [grow_succ]
  exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => mul_nonneg
    (grow_nn h0 _) (grow_nn h0 _))).trans
    (le_mul_of_one_le_left (add_nonneg (grow_nn h0 _)
      (sum_nonneg fun _ _ => mul_nonneg (grow_nn h0 _) (grow_nn h0 _))) hc)

theorem grow_bound {C : ℝ} (hc : 0 ≤ C) (m : ℕ) : grow C m ≤ (C*4)^m := by
  rw [grow, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc _)
  exact_mod_cast (catalan_eq_centralBinom_div m ▸ (Nat.div_le_self _ _).trans
    (Nat.centralBinom_le_four_pow m) : catalan m ≤ 4^m)

def BoundedAction (B : Mat I → Mat I) (M : ℝ) : Prop :=
  ∀ (U : Mat I) (r : ℝ), 0 ≤ r → (∀ x y, |U x y| ≤ r) → ∀ x y, |B U x y| ≤ M*r

theorem normal_bound (a : I → ℝ) (t : ℝ) (B : Mat I → Mat I)
    {D M T : ℝ} {N : ℕ} (hd : 1 ≤ D) (hm : 1 ≤ M) (ht : 0 ≤ T)
    (ha : ∀ x y, |(a y - a x)⁻¹| ≤ D) (hb : BoundedAction B M)
    (hN : ∀ j : ℕ, j + 2 ≤ N → |(j:ℝ)*t| ≤ T) :
    ∀ m, m ≤ N → ∀ x y, |normal a t B m x y| ≤ (D*(T+M)*4)^m := by
  let C := D*(T+M)
  have hc : 1 ≤ C := one_le_mul_of_one_le_of_one_le hd (by linarith)
  have hc0 := zero_le_one.trans hc
  have hm0 := zero_le_one.trans hm
  suffices ∀ m, m ≤ N → ∀ x y, |normal a t B m x y| ≤ grow C m from
    fun m h x y => (this m h x y).trans (grow_bound hc0 _)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk x y
    cases k with
    | zero => simp [idMat]; split <;> simp
    | succ m =>
      have hB (j : ℕ) (hj : j ≤ m) (u v : I) :
          |B (normal a t B j) u v| ≤ M * grow C j :=
        hb _ _ (grow_nn hc0 _) (ih _ (by omega) (by omega)) _ _
      have hT : |((m-1:ℕ):ℝ) * t * normal a t B (m-1) x y| ≤ T * grow C m := by
        rw [abs_mul]
        refine mul_le_mul ?_ ((ih _ (show m-1 < m+1 by omega) (by omega) x y).trans
          (grow_mono hc (by omega))) (abs_nonneg _) ht
        by_cases h : m = 0
        · simpa [h] using ht
        exact hN _ (by omega)
      have hs : |∑ i : Fin m, normal a t B (i.val+1) x y *
          B (normal a t B (m-1-i.val)) y y| ≤
          M * ∑ i : Fin m, grow C (i.val+1) * grow C (m-1-i.val) := by
        rw [mul_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
        rw [abs_mul, mul_left_comm M]
        exact mul_le_mul (ih _ (by omega) (by omega) _ _) (hB _ (by omega) _ _)
          (abs_nonneg _) (grow_nn hc0 _)
      rw [normal]
      dsimp only
      rw [div_eq_mul_inv, abs_mul, grow_succ]
      refine (mul_le_mul ((abs_sub _ _).trans (add_le_add
        ((abs_sub _ _).trans (add_le_add (hB m le_rfl x y) hT)) hs)) (ha x y)
        (abs_nonneg _) ((abs_nonneg _).trans ((abs_sub _ _).trans (add_le_add
          ((abs_sub _ _).trans (add_le_add (hB m le_rfl x y) hT)) hs)))).trans ?_
      have hn := mul_nonneg (mul_nonneg (zero_le_one.trans hd) ht)
        (show 0 ≤ ∑ i : Fin m, grow C (i.val+1) * grow C (m-1-i.val) from
          sum_nonneg fun _ _ => mul_nonneg (grow_nn hc0 _) (grow_nn hc0 _))
      dsimp only [C] at *
      linarith only [hn]
end C85
