module

public import C85.Flow
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
open PowerSeries Finset
namespace C85
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A]

theorem geom_exact (B : ℝ) (m : ℕ) :
    (∑ i : Fin m, (2*B)^i.val * B^(m-i.val)) + B^m = (2*B)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last, Nat.add_sub_cancel_left]
    have eq : (∑ i : Fin m, (2*B)^i.val * B^(m+1-i.val)) =
        (∑ i : Fin m, (2*B)^i.val * B^(m-i.val)) * B := by
      rw [sum_mul]; apply sum_congr rfl; intro i _
      rw [show m+1-i.val = m-i.val+1 by omega,pow_succ,mul_assoc]
    rw [eq, pow_one, pow_succ, pow_succ]
    linarith only [congrArg (· * B) ih]

def Grows (n : ℕ) (B : ℝ) (g : A⟦X⟧) : Prop := ∀ m, m ≤ n → ‖coeff m g‖ ≤ B^m

variable {f g : A⟦X⟧} {n : ℕ} {B : ℝ}

omit [NormedAlgebra ℂ A] [NormOneClass A] in
theorem Grows.mono {D : ℝ} (h : Grows n B f) (hb : 0 ≤ B) (hD : B ≤ D) :
    Grows n D f := fun m hm => (h m hm).trans (pow_le_pow_left₀ hb hD _)

omit [NormedAlgebra ℂ A] [NormOneClass A] in
theorem grow_mul (hb : 0 ≤ B) (hf : Grows n B f) (hg : Grows n B g) :
    Grows n (2*B) (f*g) := by
  intro m hm
  rw [coeff_tail]
  refine (norm_add_le ..).trans ?_
  rw [← geom_exact]
  refine add_le_add ((norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)) ?_
  · exact (norm_mul_le ..).trans
      (mul_le_mul (hf.mono hb (by linarith : B ≤ 2*B) _ (by omega))
        (hg _ (by omega)) (norm_nonneg _) (by positivity))
  · exact (norm_mul_le ..).trans
      ((mul_le_mul (hf m hm) (hg 0 (by omega)) (norm_nonneg _) (by positivity)).trans (by simp))

omit [NormedAlgebra ℂ A] [NormOneClass A] in
theorem grow_divide (hb : 0 ≤ B) (hf : Grows n B f) (hg : Grows n B g) :
    Grows n (2*B) (divide f g) := by
  intro m hm
  simp only [divide,coeff_mk]
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [divideAux.eq_1 f g m]
    refine (norm_sub_le ..).trans ?_
    rw [add_comm, ← geom_exact]
    refine add_le_add ((norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)) (hf m hm)
    exact (norm_mul_le ..).trans (mul_le_mul (ih _ i.isLt (by omega)) (hg _ (by omega))
      (norm_nonneg _) (by positivity))

theorem grow_flow (hb : 0 ≤ B) (d : A⟦X⟧)
    (hd : ∀ j, 1 ≤ j → j ≤ n → (n:ℝ) * ‖coeff j d‖ ≤ B^j) :
    Grows n (2*B) (flow n d) := by
  intro m hm
  simp only [flow,coeff_mk]
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => rw [run]; simp
    | succ m =>
      rw [run,norm_smul, norm_div,Complex.norm_natCast,Complex.norm_natCast]
      have h1 : (1:ℝ) ≤ ↑(m+1:ℕ) := by exact_mod_cast Nat.succ_pos m
      refine (mul_le_mul (div_le_self (Nat.cast_nonneg _) h1) (norm_sum_le ..)
        (norm_nonneg _) (Nat.cast_nonneg _)).trans ?_
      rw [mul_sum,← geom_exact]
      refine le_add_of_le_of_nonneg (sum_le_sum fun i _ => ?_) (by positivity)
      refine (mul_le_mul_of_nonneg_left (norm_mul_le ..) (Nat.cast_nonneg _)).trans ?_
      rw [mul_left_comm (n:ℝ)]
      exact mul_le_mul (ih _ i.isLt (by omega)) (hd _ (by omega) (by omega))
        (by positivity) (by positivity)

theorem grow_defect {k : ℕ} {p : ℝ} (hb : 1 ≤ B) (hp : 1 ≤ p)
    (hn : (n:ℝ) ≤ p^k)
    (he : ∀ i, i ≤ k → coeff i f + (if i = 1 then 1 else 0) = coeff i g)
    (hf : ∀ i, i ≤ n+1 → ‖coeff i f‖ ≤ B^(i+1))
    (hg : ∀ i, i ≤ n+1 → ‖coeff i g‖ ≤ B^(i+1)) :
    Grows n (2*(2*B^3*p)) (flow n (defect f g)) := by
  have hB := zero_le_one.trans hb
  have hP := zero_le_one.trans hp
  apply grow_flow (by positivity)
  intro j hj hjn
  simp only [defect,coeff_mk,ite_eq_right (show j ≠ 0 by omega),add_zero]
  by_cases hjk : j < k
  · have h := he (j+1) (by omega)
    rw [ite_eq_right (show j+1 ≠ 1 by omega),add_zero] at h
    rw [h,sub_self,norm_zero,mul_zero]
    positivity
  have h2 := (norm_sub_le ..).trans (add_le_add (hf (j+1) (by omega)) (hg (j+1) (by omega)))
  have h3 : (n:ℝ) ≤ p^j := hn.trans (pow_le_pow_right₀ hp (by omega))
  rw [mul_pow,mul_pow,← pow_mul,mul_comm _ (p^j)]
  refine mul_le_mul h3 ?_ (norm_nonneg _) (by positivity)
  rw [← two_mul] at h2
  exact h2.trans (mul_le_mul (le_self_pow₀ (by norm_num) (by omega))
    (pow_le_pow_right₀ hb (by omega)) (by positivity) (by positivity))

end C85
