module

public import C85.Normal

/-! A finite block. Every arm has forward edges and adjustable returns to the center.
Different return lengths share their initial path. -/
@[expose] public section
noncomputable section
open Finset
namespace C85
abbrev Slot (M K : ℕ) := Fin M × Fin K
abbrev Node (M K : ℕ) := Option (Slot M K)
abbrev Weights (M K : ℕ) := Fin K → Fin M → ℝ

variable {M K : ℕ}
def ht : Node M K → ℕ
  | none => 0
  | some (_, j) => j.val + 1
def prev (s : Slot M K) : Node M K :=
  if h : 0 < s.2.val then some (s.1, ⟨s.2.val-1, by omega⟩) else none
@[simp] theorem ht_prev (s : Slot M K) : ht (prev s) = s.2.val := by
  unfold prev; split <;> simp [ht] <;> omega

def act (b : Weights M K) (U : Mat (Node M K)) : Mat (Node M K)
  | none, y => ∑ j, ∑ i, b j i * U (some (i,j)) y
  | some s, y => U (prev s) y

theorem act_bound {b : Weights M K} {r : ℝ} (hr : 0 ≤ r) (hb : ∀ j i, |b j i| ≤ r) :
    BoundedAction (act b) (1+K*(M*r)) := by
  intro U v hv hu x y
  cases x with
  | some s =>
    exact (hu (prev s) y).trans (le_mul_of_one_le_left hv (by simp; positivity))
  | none =>
    rw [act]
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _ : Fin K, ∑ _ : Fin M, r*v := sum_le_sum fun j _ =>
        (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul (hb j i) (hu _ y) (abs_nonneg _) hr)
      _ ≤ _ := by simp; nlinarith

structure Chart (M K : ℕ) where
  a : Node M K → ℝ
  inj : Function.Injective a
  sep : ∀ x y, ht x ≠ ht y → 1 ≤ |a y - a x|
  size : ∀ x, |a x| ≤ (2*(K:ℝ)+2)

namespace Chart
variable (c : Chart M K) (t : ℝ) (b : Weights M K)

abbrev G := normal c.a t (act b)
abbrev L := diagC c.a t (act b)

theorem vanish (m : ℕ) (x y : Node M K) (h : ht y + m < ht x) :
    c.G t b m x y = 0 := by
  induction m using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    cases m with
    | zero =>
      have hne : x ≠ y := fun e => by subst x; omega
      simp [G, idMat, hne]
    | succ m =>
      cases x with
      | none => simp [ht] at h
      | some s =>
        change ht y + (m+1) < s.2.val+1 at h
        unfold G at *
        rw [normal]
        dsimp only [act]
        rw [ih m (by omega) (prev s) (by rw [ht_prev]; omega)]
        rw [ih (m-1) (by omega) (some s) (by change ht y + _ < s.2.val+1; omega)]
        rw [sum_eq_zero (fun i _ => mul_eq_zero_of_left
          (ih (i.val+1) (by omega) (some s) (by change ht y + _ < s.2.val+1; omega)) _)]
        simp

theorem front (m : ℕ) (s : Slot M K) (y : Node M K)
    (h : ht y + m = s.2.val) :
    c.G t b (m+1) (some s) y =
      c.G t b m (prev s) y / (c.a y - c.a (some s)) := by
  unfold G
  rw [normal]
  dsimp only [act]
  have hv := c.vanish t b (m-1) (some s) y (by change ht y + _ < s.2.val+1; omega)
  unfold G at hv
  rw [hv]
  rw [sum_eq_zero (fun i _ => mul_eq_zero_of_left
    (c.vanish t b (i.val+1) (some s) y (by change ht y + _ < s.2.val+1; omega)) _)]
  simp

theorem front_bound (m : ℕ) (x y : Node M K) (h : ht y + m = ht x) :
    |c.G t b m x y| ≤ 1 := by
  induction m generalizing x with
  | zero => simp [G,idMat]; split <;> simp
  | succ m ih =>
    cases x with
    | none => simp [ht] at h
    | some s =>
      change ht y + _ = s.2.val+1 at h
      rw [c.front t b m s y (by omega), abs_div]
      have he := c.sep (some s) y (by change s.2.val+1 ≠ ht y; omega)
      exact div_le_one_of_le₀ ((ih (prev s) (by rw [ht_prev]; omega)).trans he)
        (abs_nonneg _)

theorem front_other (m : ℕ) (s z : Slot M K)
    (h : z.2.val + m = s.2.val) (hne : s.1 ≠ z.1) :
    c.G t b m (some s) (some z) = 0 := by
  induction m generalizing s with
  | zero =>
    have hs : s ≠ z := fun e => hne (congrArg Prod.fst e)
    simp [G,idMat,hs]
  | succ m ih =>
    rw [c.front t b m s (some z) (by change z.2.val+1+m = _; omega)]
    unfold prev
    rw [dite_eq_left (show 0 < s.2.val by omega)]
    rw [ih (s.1, ⟨s.2.val-1, by omega⟩) (by dsimp; omega) hne, zero_div]

def gap (K : ℕ) : ℝ := 4*(K:ℝ)+4
theorem front_lower (m : ℕ) (x : Node M K) (h : ht x = m) :
    1 ≤ |c.G t b m x none| * gap K ^ m := by
  induction m generalizing x with
  | zero =>
    cases x with
    | none => simp [G,idMat]
    | some s => simp [ht] at h
  | succ m ih =>
    cases x with
    | none => simp [ht] at h
    | some s =>
      change s.2.val+1 = m+1 at h
      rw [c.front t b m s none (by simp [ht]; omega), abs_div, pow_succ]
      have h1 := c.sep (some s) none (by simp [ht])
      have h2 : |c.a none - c.a (some s)| ≤ gap K := by
        unfold gap
        linarith [abs_sub (c.a none) (c.a (some s)), c.size none, c.size (some s)]
      have h3 := ih (prev s) (by rw [ht_prev]; omega)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      rw [one_mul, ← mul_assoc]
      exact h2.trans (le_mul_of_one_le_left (by unfold gap; positivity) h3)

end Chart
end C85
