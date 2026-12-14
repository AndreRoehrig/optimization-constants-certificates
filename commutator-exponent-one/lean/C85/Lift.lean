module

public import C85.Basis
public import C85.Growth

@[expose] public section
noncomputable section
open Finset PowerSeries
namespace C85
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M K : ℕ}

theorem act_mul (b : Weights M K) (g : Mat (Node M K)) (x y : Node M K) :
    ∑ j, g j y * act b (idMat _) x j = act b g x y := by
  cases x with
  | some s => simp [act,idMat]
  | none =>
    simp only [act,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp [idMat,mul_comm]

omit [CompleteSpace H] in
theorem act_apply {U V : Op H} (b : Weights M K) (g : Mat (Node M K))
    (e : Node M K → H)
    (hU : ∀ y, U (e y) = ∑ x, (act b (idMat _) x y : ℂ) • e x)
    (hV : ∀ y, V (e y) = ∑ x, (g x y : ℂ) • e x) (y : Node M K) :
    (U * V) (e y) = ∑ x, (act b g x y : ℂ) • e x := by
  rw [mul_apply_eq_comp,hV,map_sum]
  simp only [map_smul,hU,smul_sum,smul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_smul,← act_mul b g x y,Complex.ofReal_sum]
  simp

omit [CompleteSpace H] in
theorem lift_eq {u v : Op H} {g l : ℕ → Op H} (e : Node M K → H)
    (c : Chart M K) (t : ℝ) (b : Weights M K)
    (hu : ∀ x, u (e x) = (c.a x : ℂ) • e x)
    (hv : ∀ y, v (e y) = ∑ x, (act b (idMat _) x y : ℂ) • e x)
    (hg : ∀ m y, g m (e y) = ∑ x, (c.G t b m x y : ℂ) • e x)
    (hl : ∀ m y, l m (e y) = (c.L t b m y : ℂ) • e y)
    (m : ℕ) (y : Node M K) :
    (u * g (m+1) - g (m+1) * u + v * g m -
      (((m-1:ℕ):ℂ) * t) • g (m-1)) (e y) =
    (∑ i : Fin (m+1), g i.val * l (m-i.val)) (e y) := by
  simp only [sub_apply,add_apply,
    smul_apply, act_apply b _ e hv (hg m), sum_apply,
    mul_apply_eq_comp,hu,hg,map_sum,map_smul,hl]
  simp only [smul_sum,smul_smul,← sum_sub_distrib,← sum_add_distrib]
  rw [sum_comm (s := (univ : Finset (Fin (m+1))))]
  apply sum_congr rfl
  intro x _
  rw [← sum_smul,← sub_smul,← add_smul,← sub_smul]
  have h := congrArg Complex.ofReal (normal_eq c.a c.inj t (act b) m x y)
  simp only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_sum] at h
  simp_rw [show ∀ i : Fin (m+1), ((c.L t b (m-i.val) y:ℂ) * c.G t b i.val x y) =
    ((c.G t b i.val x y:ℂ) * c.L t b (m-i.val) y) from fun _ => mul_comm _ _]
  unfold Chart.L Chart.G
  congr 1
  linear_combination h

end C85
