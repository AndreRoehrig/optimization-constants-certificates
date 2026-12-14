module

public import C85.Gauge
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

@[expose] public section
noncomputable section
namespace C85
open PowerSeries Optim.Commutators
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {n : ℕ} {q : ℝ} {u v w : Op H} {f : PowerSeries (Op H)}

private theorem shift_eq {A : Type} [AddCommGroup A] {x y a b : A} (e : a = b)
    (h : x + a = y + b) : x = y := add_right_cancel (e ▸ h : x + b = y + b)

omit [CompleteSpace H] in
theorem first (he : Good n q u v w f) :
    Optim.Commutators.commutator u (-coeff 1 f) = v-w := by
  have h := congrArg (coeff 1) he.2.2
  rw [show 1 = 0+1 from rfl,add_mul,map_add,pencil_left,map_add,deriv_succ,
    pencil,mul_add,map_add,coeff_mul_C,← mul_assoc,xsucc,coeff_mul_C,he.1] at h
  rw [← (commute_X_pow f 2).eq] at h
  simp [pow_two,← mul_assoc] at h
  unfold Optim.Commutators.commutator
  rw [mul_neg,neg_mul]
  apply shift_eq h
  abel

omit [CompleteSpace H] in
theorem recurrence (he : Good n q u v w f) (hn : 0 < n) (j : ℕ) :
    Optim.Commutators.commutator ((n:ℂ) • v) (-coeff (j+1) f) +
    Optim.Commutators.commutator ((n:ℂ) • u) (-coeff (j+2) f) +
    (-coeff (j+1) f) * Optim.Commutators.commutator ((n:ℂ) • u) (-coeff 1 f) =
      ((n:ℂ)-j) • coeff j f := by
  have h := congrArg (coeff (j+2)) he.2.2
  rw [add_mul,map_add,coeff_X_pow_mul,show j+2 = j+1+1 from rfl,
    pencil_left,map_add,deriv_succ,pencil,mul_add,map_add,coeff_mul_C,
    ← mul_assoc,xsucc,coeff_mul_C,Nat.add_sub_cancel,Complex.ofReal_inv,
    Complex.ofReal_natCast] at h
  have hh := congrArg ((n:ℂ) • ·) h
  have hne : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [smul_add, smul_smul, mul_left_comm (n:ℂ) (j:ℂ),
    mul_inv_cancel₀ hne,mul_one] at hh
  have h1 : Optim.Commutators.commutator ((n:ℂ) • u) (-coeff 1 f) = (n:ℂ) • (v-w) := by
    rw [← first he]
    simp [Optim.Commutators.commutator,Algebra.smul_mul_assoc,Algebra.mul_smul_comm]
  rw [h1]
  simp only [Optim.Commutators.commutator,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,
    sub_smul,mul_neg,neg_mul,mul_sub,smul_neg,smul_sub]
  apply shift_eq hh
  abel

def col (n : ℕ) (f : PowerSeries (Op H)) (i : Fin n) := -coeff (n-i.val) f

theorem rows (hn : 0 < n) (he : Good n q u v w f) (i : Fin n) (hi : 0 < i.val) :
    templateResidual hn 1 ((n:ℂ) • u) ((n:ℂ) • v) (col n f) i = 0 := by
  let j := n - 1 - i.val
  have hc : col n f i = -coeff (j+1) f := by
    unfold col; rw [show n - i.val = j+1 by unfold j; omega]
  have hp : previousValue (col n f) i = -coeff (j+2) f := by
    rw [previousValue,dite_eq_left hi,col]
    dsimp only
    rw [show n - (i.val-1) = j+2 by unfold j; omega]
  have hl : col n f (lastIndex n hn) = -coeff 1 f := by
    rw [col,lastIndex_val,show n-(n-1)=1 by omega]
  have hnext : nextWeightedValue (col n f) i -
      (if i = lastIndex n hn then (n:ℂ) • (1:Op H) else 0) =
      -(((n:ℂ)-j) • coeff j f) := by
    by_cases h : i = lastIndex n hn
    · have hz : j = 0 := by simp [j,h]
      rw [ite_eq_left h,hz,he.1]
      unfold nextWeightedValue
      rw [dite_eq_right (by rw [h,lastIndex_val]; omega)]
      simp
    · have hlt : i.val+1 < n := by
        by_contra! ho
        apply h
        apply Fin.ext
        rw [lastIndex_val]; omega
      rw [nextWeightedValue,dite_eq_left hlt,ite_eq_right h,sub_zero,col]
      dsimp only
      have e : (i.val+1:ℕ) + j = n := by unfold j; omega
      rw [show n - (i.val+1) = j by omega, smul_neg]
      congr 2
      exact eq_sub_of_add_eq (by exact_mod_cast e)
  rw [templateResidual,Complex.ofReal_one,one_smul,one_smul,hc,hp,hl]
  have ha := recurrence he hn j
  apply shift_eq ha.symm
  apply shift_eq hnext.symm
  abel

end C85
