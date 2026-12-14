import C35b.Funds
noncomputable section
namespace C35b
open Grid Finset
open scoped RealInnerProductSpace
variable {S : List Step} {l h d a n t : ℕ} {U : ℝ} {i k j : Fin d}

theorem charge_le_total (S : List Step) (ht : t ≤ S.length) : charge S 0 t ≤ total S := by
  have ha : mult S 0 * charge S 0 t ≤ reach S 0 t * expense S 0 t := charge_compare S ht 0
  simp only [mult,reach,ite_true,one_mul] at ha
  refine ha.trans (le_trans ?_ (expense_le S 0))
  unfold expense
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk; simp at hk ⊢; omega
  · exact fun k _ _ => force_pos ..

theorem charge_mono (S : List Step) (h : a ≤ t) : charge S 0 a ≤ charge S 0 t := by
  have hs (i : ℕ) : loadW S a i ≤ loadW S t i := by
    apply mul_le_mul_of_nonneg_left _ (eta_pos S i)
    unfold spanW
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj; simp at hj ⊢; omega
    · exact fun j _ _ => retain_pos ..
  unfold charge
  apply le_trans (sum_le_sum (s := Ioc 0 a) (fun i _ => hs i))
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj; simp at hj ⊢; omega
  · exact fun j _ _ => loadW_pos ..

def depth (S : List Step) (l : ℕ) := 2/(2+charge S 0 (l-1))
theorem depth_pos (S : List Step) (l) : 0 < depth S l :=
  div_pos (by norm_num) (by linarith [charge_pos S 0 (l-1)])

def starter (S : List Step) (l : ℕ) (i : Fin d) : Chain d i where
  x := basis i (-1)
  start := by simp
  f x := huber (depth S l) (-x i)/2
  g x := basis i (-(capGrad (depth S l) (-x i)/2))
  reserve := by
    intro y z
    rw [basis_left,PiLp.sub_apply,basis_sub,norm_basis,sq_abs,basis_same,basis_same]
    linarith [huber_support (depth_pos S l).le (-(y i)) (-(z i))]
  zero := by simp [huber_zero (depth_pos S l).le]
  nonneg y := div_nonneg (huber_pos (depth_pos S l).le _) (by norm_num)
  push y := by
    rw [basis_same]
    exact neg_nonpos.mpr (div_nonneg (le_min (depth_pos S l).le (le_max_left ..)) (by norm_num))

namespace starter
variable (S : List Step) (l : ℕ) (i : Fin d)

theorem axis (t : ℕ) : (starter S l i).V S t = basis i ((starter S l i).V S t i) := by
  ext j
  by_cases h : j = i
  · subst j; simp
  have hz := (starter S l i).still S j (basis_other h _) (fun y => basis_other h _) t
  rw [hz.2,basis_other h]

theorem push (t) : (starter S l i).g ((starter S l i).X S t) i = -(capGrad (depth S l) (-(starter S l i).X S t i)/2) :=
  basis_same ..

theorem approach (ht : t ≤ l-1) :
    (starter S l i).X S t i = -1+charge S 0 t*(depth S l/2) ∧ (starter S l i).X S t i ≤ -depth S l := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have he (k) (hk : k ∈ Ioc 0 t) :
        loadW S t k * (starter S l i).g ((starter S l i).X S (k-1)) i = loadW S t k * -(depth S l/2) := by
      have hb := mem_Ioc.mp hk
      have hx := (ih (k-1) (by omega) (by omega)).2
      rw [push,capGrad,min_eq_left (le_trans (by linarith : depth S l ≤ -(starter S l i).X S (k-1) i)
        (le_max_right ..))]
    have hu := ((starter S l i).motion S i 0).pos (Nat.zero_le t)
    dsimp only at hu
    rw [sum_congr rfl he,← sum_mul] at hu
    have hx : (starter S l i).X S 0 i = -1 := basis_same ..
    have hv : (starter S l i).V S 0 i = 0 := rfl
    rw [hx,hv] at hu
    have hd : depth S l*(2+charge S 0 (l-1)) = 2 := div_mul_cancel₀ _
      (by linarith [charge_pos S 0 (l-1)])
    have hc := mul_le_mul_of_nonneg_right (charge_mono S ht) (depth_pos S l).le
    unfold charge at *
    constructor <;> linarith

theorem start : (starter S l i).X S (l-1) i = -depth S l := by
  have hd : depth S l*(2+charge S 0 (l-1)) = 2 := div_mul_cancel₀ _
    (by linarith [charge_pos S 0 (l-1)])
  linarith [(approach S l i le_rfl).1]

end starter
end C35b
