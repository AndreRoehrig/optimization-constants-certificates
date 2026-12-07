import C89d.Record
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

namespace C89d
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V]

def weight {n : ℕ} (w : V → ℝ) (v : Fin n → V) : ℝ := ∏ i, w (v i)
def sample {n : ℕ} (w : V → ℝ) (f : (Fin n → V) → ℝ) : ℝ := by
  classical exact ∑ v, weight w v * f v

omit [Fintype V] in
theorem weight_nonneg {n : ℕ} {w : V → ℝ} (hw : Nonneg w) (v : Fin n → V) :
    0 ≤ weight w v := Finset.prod_nonneg fun i _ => hw (v i)

theorem sample_mono {n : ℕ} {w : V → ℝ} (hw : Nonneg w) {f g : (Fin n → V) → ℝ}
    (h : ∀ v, f v ≤ g v) : sample w f ≤ sample w g := by
  classical exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (weight_nonneg hw v)

theorem sample_add {n : ℕ} (w : V → ℝ) (f g : (Fin n → V) → ℝ) :
    sample w (fun v => f v + g v) = sample w f + sample w g := by
  classical simp [sample, mul_add, Finset.sum_add_distrib]

theorem sample_mul {n : ℕ} (w : V → ℝ) (a : ℝ) (f : (Fin n → V) → ℝ) :
    sample w (fun v => a * f v) = a * sample w f := by
  classical unfold sample
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem sample_cons {n : ℕ} (w : V → ℝ) (f : (Fin (n+1) → V) → ℝ) :
    sample w f = ∑ x, w x * sample w (fun y => f (Fin.cons x y)) := by
  classical
  unfold sample
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => V)).sum_comp
    (fun z => weight w z * f z), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change weight w (Fin.cons x y) * f (Fin.cons x y) = _
  simp [weight, Fin.prod_univ_succ, mul_assoc]

theorem sample_one (n : ℕ) (w : V → ℝ) :
    sample (n := n) w (fun _ => 1) = mass w^n := by
  induction n with
  | zero => classical simp [sample, weight]
  | succ n ih =>
    rw [sample_cons]
    simp only [ih, ← Finset.sum_mul, pow_succ']
    rfl

theorem sample_split {r s : ℕ} (w : V → ℝ) (f : (Fin (r+s) → V) → ℝ) :
    sample w f = sample w (fun x : Fin r → V => sample w (fun y : Fin s → V => f (Fin.append x y))) := by
  classical
  unfold sample
  rw [← (Fin.appendEquiv r s).sum_comp (fun z => weight w z * f z), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change weight w (Fin.append x y) * f (Fin.append x y) = _
  simp [weight, Fin.prod_univ_add, mul_assoc]

/-- Relabelling the sampled positions preserves every expectation. -/
theorem sample_permute {n : ℕ} (w : V → ℝ) (p : Equiv.Perm (Fin n)) (f : (Fin n → V) → ℝ) :
    sample w (fun v => f (v ∘ p)) = sample w f := by
  classical
  unfold sample
  let e := p.symm.arrowCongr (Equiv.refl V)
  calc
    _ = ∑ v, weight w (e v) * f (e v) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      change weight w v * f (v ∘ p) = weight w (v ∘ p) * f (v ∘ p)
      rw [show weight w (v ∘ p) = weight w v from Equiv.prod_comp p (fun i => w (v i))]
    _ = _ := Equiv.sum_comp e (fun z => weight w z * f z)

/-- A coordinate of an integer Gram factor, evaluated on two disjoint tails
of the same ordered roots, has nonnegative mean. Tail collisions as vertex
values are allowed because positions are sampled with replacement. -/
theorem conditional_square {r m : ℕ} {w : V → ℝ} (hw : Nonneg w)
    (φ : (Fin r → V) → (Fin m → V) → ℝ) :
    0 ≤ sample w (fun root : Fin r → V =>
      sample w (fun left : Fin m → V =>
        sample w (fun right : Fin m → V => φ root left * φ root right))) := by
  classical
  simp_rw [sample_mul]
  unfold sample
  refine Finset.sum_nonneg fun root _ => mul_nonneg (weight_nonneg hw root) ?_
  change 0 ≤ ∑ left, weight w left * (φ root left * ∑ right, weight w right * φ root right)
  simp only [← mul_assoc, ← Finset.sum_mul]
  exact mul_self_nonneg _

def cliqueKernel (c : V → V → ℝ) : (n : ℕ) → (Fin n → V) → ℝ
  | 0, _ => 1
  | n+1, v => (∏ i : Fin n, c (v 0) (v i.succ)) * cliqueKernel c n (fun i => v i.succ)

theorem sample_clique (w : V → ℝ) (c : V → V → ℝ) (n : ℕ) :
    sample w (cliqueKernel c n) = clique c n w := by
  classical
  induction n generalizing w with
  | zero => simp [sample, weight, cliqueKernel, clique]
  | succ n ih =>
    rw [sample_cons, clique]
    refine Finset.sum_congr rfl fun x _ => congrArg (fun t => w x*t) ?_
    rw [← ih]
    unfold sample
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [cliqueKernel, Fin.cons_zero, Fin.cons_succ, weight, nbr, Finset.prod_mul_distrib]
    ring

omit [Fintype V] in
theorem kernel_between {c : V → V → ℝ} (hc : Colour c) (n : ℕ) (v : Fin n → V) :
    0 ≤ cliqueKernel c n v ∧ cliqueKernel c n v ≤ 1 := by
  induction n with
  | zero => simp [cliqueKernel]
  | succ n ih =>
    have h := ih (fun i => v i.succ)
    have h₀ : 0 ≤ ∏ i : Fin n, c (v 0) (v i.succ) := Finset.prod_nonneg fun i _ => hc.nonneg _ _
    have h₁ : (∏ i : Fin n, c (v 0) (v i.succ)) ≤ 1 :=
      Finset.prod_le_one (fun i _ => hc.nonneg _ _) (fun i _ => hc.le_one _ _)
    exact ⟨mul_nonneg h₀ h.1, (mul_le_mul h₁ h.2 h.1 zero_le_one).trans_eq (one_mul _)⟩

end
end C89d
