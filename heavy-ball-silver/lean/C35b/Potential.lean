import C35b.Duration
noncomputable section
namespace C35b.Grid
open Finset
variable {D : Grid} {a A B N i j u : ℕ} {R : ℕ → ℝ}

def pot (D : Grid) (R : ℕ → ℝ) (N i : ℕ) :=
  D.dur N i + 2*(∑ k ∈ Icc i (i+N), R k) + N*R i

theorem pot_step (D : Grid) (R : ℕ → ℝ) (N i) :
    D.pot R N (i+1) - D.pot R N i = D.driftCost R N i + N*(R (i+1)-R i) := by
  have ht : Icc i (i+1+N) = insert i (Icc (i+1) (i+1+N)) := by ext; simp; omega
  have hu : Icc i (i+1+N) = insert (i+1+N) (Icc i (i+N)) := by ext; simp; omega
  have he := congrArg (fun t => ∑ k ∈ t, R k) (ht.symm.trans hu)
  rw [sum_insert (by simp),sum_insert (by simp)] at he
  unfold pot driftCost; linarith

theorem pot_mono (K : Budget D R A B) (ha : A ≤ i) (h : i ≤ j) (hb : j+N ≤ B) :
    N*(R j-R i) + ∑ k ∈ Ico i j, D.driftCost R N k = D.pot R N j-D.pot R N i ∧
    N*(R j-R i) ≤ D.pot R N j-D.pot R N i ∧ D.pot R N i ≤ D.pot R N j := by
  have he : N*(R j-R i) + ∑ k ∈ Ico i j, D.driftCost R N k = D.pot R N j-D.pot R N i := by
    clear hb
    induction j,h using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [sum_Ico_succ_top hj]
      linarith [D.pot_step R N j]
  have hs : 0 ≤ ∑ k ∈ Ico i j, D.driftCost R N k :=
    sum_nonneg fun k hk => drift_nn K (ha.trans (mem_Ico.mp hk).1)
      (by have := mem_Ico.mp hk; omega)
  have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sub_nonneg.mpr (K.mono h))
  exact ⟨he,by linarith,by linarith⟩

theorem sum_between (K : Budget D R A B) (h : i ≤ j) :
    (N+1:ℕ)*R i ≤ ∑ k ∈ Icc i (i+N), R k ∧
    (∑ k ∈ Icc i (i+N), R k) ≤ (N+1:ℕ)*R (j+N) := by
  have he : #(Icc i (i+N)) = N+1 := by rw [Nat.card_Icc]; omega
  constructor
  · simpa [he] using (sum_le_sum (s := Icc i (i+N)) (f := fun _ => R i) (g := R)
      (fun k hk => K.mono (mem_Icc.mp hk).1))
  · simpa [he] using (sum_le_sum (s := Icc i (i+N)) (f := R) (g := fun _ => R (j+N))
      (fun k hk => K.mono (by have := mem_Icc.mp hk; omega)))

theorem pot_dist (K : Budget D R A B) (h : i ≤ j) :
    D.pot R N j-D.pot R N i ≤ D.dur N j-D.dur N i+
      (3*N+2:ℝ)*(R (j+N)-R i) := by
  have hl := (sum_between (N := N) K h).1
  have hu := (sum_between (N := N) K (le_refl j)).2
  push_cast at hl hu
  unfold pot
  linarith [mul_le_mul_of_nonneg_left (K.mono (show j ≤ j+N by omega))
    (Nat.cast_nonneg (α := ℝ) N)]

theorem pot_lower (K : Budget D R A B) (h : i ≤ j) :
    D.dur N j-D.dur N i ≤ D.pot R N j-D.pot R N i := by
  induction j,h using Nat.le_induction with
  | base => simp
  | succ t _ ih =>
    have hh := D.pot_step R N t
    unfold driftCost at hh
    linarith [K.mono (show t ≤ t+1+N by omega), mul_le_mul_of_nonneg_left
      (K.mono (Nat.le_succ t)) (Nat.cast_nonneg (α := ℝ) N)]

structure Quiet (D : Grid) (R : ℕ → ℝ) (A B N u : ℕ) : Prop where
  K : Budget D R A B
  left : A ≤ u
  right : u+3*N ≤ B
  large : 1000000 ≤ N
  bound : D.pot R N (u+2*N)-D.pot R N u < tolerance

namespace Quiet
variable (Q : Quiet D R A B N u)
include Q

theorem change (hi : u ≤ i) (hj : j ≤ u+2*N) : N*(R j-R i) < tolerance := by
  have hh := (pot_mono Q.K Q.left (show u ≤ u+2*N by omega)
    (by have := Q.right; omega : u+2*N+N ≤ B)).2.1
  linarith [Q.bound,mul_le_mul_of_nonneg_left (sub_le_sub (Q.K.mono hj) (Q.K.mono hi))
    (Nat.cast_nonneg (α := ℝ) N)]

theorem compare (hi : u ≤ i) (hj : i ≤ u+N) : |D.dur N i - D.dur N u| ≤ 1 := by
  have hw := Q.right
  have hp := (pot_mono Q.K Q.left hi (by omega : i+N ≤ B)).2.2
  have hq := (pot_mono Q.K (Q.left.trans hi) (by omega : i ≤ u+2*N)
    (by omega : u+2*N+N ≤ B)).2.2
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := Q.large; omega)
  have hr := Q.change (le_refl u) (by omega : i+N ≤ u+2*N)
  have h1 := le_mul_of_one_le_left (sub_nonneg.mpr (Q.K.mono (by omega : u ≤ i+N))) hN
  have hl := pot_dist (N := N) Q.K hi
  have hu := pot_lower (N := N) Q.K hi
  rw [abs_le]
  constructor <;> linarith [tol_small,Q.bound]
end Quiet
end C35b.Grid
