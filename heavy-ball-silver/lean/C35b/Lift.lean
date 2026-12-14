import C35b.Frame
noncomputable section
namespace C35b.Grid
open scoped RealInnerProductSpace
variable {D : Grid} {d a n : ℕ} {i j k : Fin d}
namespace Table
variable (T : Table D a n) (i k j : Fin d)

def lift (s x y : ℝ) := basis i s - T.C⁻¹ • T.vec i k j (s-x) (s-y)

theorem linear (r s x y t z w : ℝ) :
    T.lift i k j (s+r*t) (x+r*z) (y+r*w) =
      T.lift i k j s x y + r • T.lift i k j t z w := by
  ext l
  simp only [lift,vec,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,basis_apply,smul_eq_mul,
    aux,out]
  split_ifs <;> ring

theorem lift_sub (s x y t z w : ℝ) :
    T.lift i k j s x y - T.lift i k j t z w = T.lift i k j (s-t) (x-z) (y-w) := by
  simpa [sub_eq_add_neg] using (T.linear i k j (-1) s x y t z w).symm

@[simp] theorem lift_zero : T.lift i k j 0 0 0 = 0 := by simp [lift]
@[simp] theorem lift_one : T.lift i k j 1 1 1 = basis i 1 := by simp [lift]

def Z (X : Space d) (U : ℝ) (t : ℕ) :=
  X + U • T.lift i k j (D.x t-D.x a) (T.u.X t) (T.v.X t)
def W (U : ℝ) (t : ℕ) := U • T.lift i k j 1 (T.u.V t) (T.v.V t)
def grad (U : ℝ) (t : ℕ) := (U/T.C) • T.vec i k j (T.u.G t) (T.v.G t)

variable (X : Space d) (U : ℝ)
theorem kick (t : ℕ) :
    T.W i k j U (t+1) = T.W i k j U t - D.m t • T.grad i k j U t := by
  unfold W grad
  rw [T.u.flow.kick,T.v.flow.kick]
  have hh := T.linear i k j (D.m t) 1 (T.u.V t) (T.v.V t) 0 (-(T.u.G t)) (-(T.v.G t))
  simp only [mul_zero,add_zero,mul_neg,← sub_eq_add_neg] at hh
  rw [hh,show T.lift i k j 0 (-T.u.G t) (-T.v.G t) =
    -(T.C⁻¹ • T.vec i k j (T.u.G t) (T.v.G t)) by simp [lift]]
  simp only [smul_add,smul_neg,smul_smul,div_eq_mul_inv,mul_left_comm,sub_eq_add_neg]

theorem drift (t : ℕ) :
    T.Z i k j X U (t+1) = T.Z i k j X U t + (D.x (t+1)-D.x t) • T.W i k j U (t+1) := by
  unfold Z W
  rw [T.u.flow.drift,T.v.flow.drift,
    show D.x (t+1)-D.x a = D.x t-D.x a + (D.x (t+1)-D.x t)*1 by ring,T.linear,
    smul_add,add_assoc,smul_comm U]

theorem start : T.Z i k j X U a = X ∧ T.W i k j U a = basis i U := by
  constructor
  · simp [Z,T.u.zero,T.v.zero]
  · ext l; simp [W,T.u.first,T.v.first,basis_apply]

theorem finish : T.W i k j U n = basis j (U*T.Q) := by
  have he : T.out (1-T.u.V n) (1-T.v.V n) = -(T.C*T.Q) := by
    change -(T.b*(1+T.b)+T.c*(1+T.c))/T.Q = _
    rw [div_eq_iff T.Qpos.ne',neg_mul,mul_assoc,← sq,T.Qsq,mul_div_cancel₀ _ T.Cpos.ne']
    unfold B; ring
  have hs : T.aux (1-T.u.V n) (1-T.v.V n) = 0 := by
    change T.w*((1+T.c)*(1+T.b)-(1+T.b)*(1+T.c)) = 0
    ring
  have hC := T.Cpos
  unfold W lift vec
  rw [he,hs,show 1-T.u.V n+(1-T.v.V n) = T.C by unfold C b c; ring,basis_zero,add_zero]
  ext l
  simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,basis_apply,smul_eq_mul]
  split_ifs <;> field_simp <;> ring

theorem grad_zero : T.grad i k j U a = 0 ∧ T.grad i k j U n = 0 := by
  simp [grad,T.u.off,T.v.off,T.u.done,T.v.done]

variable {i k j} (H : Axes i k j)
include H
theorem dual (s x y a' b' : ℝ) :
    ⟪T.vec i k j a' b',T.lift i k j s x y⟫ = a'*x+b'*y := by
  rw [lift,inner_sub_right,basis_right,T.entry H,real_inner_smul_right,T.inner H,
    inv_mul_cancel_left₀ T.Cpos.ne']
  ring

theorem forward (hU : 0 < U) {t : ℕ} (ht : t ≤ n) : 0 ≤ T.W i k j U t i := by
  have h1 := T.u.flow.dec T.u.nn ht
  have h2 := T.v.flow.dec T.v.nn ht
  unfold W lift
  rw [PiLp.smul_apply,smul_eq_mul,PiLp.sub_apply,basis_same,PiLp.smul_apply,smul_eq_mul,T.entry H]
  apply mul_nonneg hU.le
  rw [sub_nonneg,inv_mul_le_iff₀ T.Cpos]
  unfold C b c; linarith

theorem rise (hU : 0 < U) {t : ℕ} (ha : a ≤ t) (ht : t ≤ n) :
    X i ≤ T.Z i k j X U t i := by
  induction t,ha using Nat.le_induction with
  | base => rw [(T.start i k j X U).1]
  | succ t ha ih =>
    rw [T.drift,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    exact (ih (by omega)).trans (le_add_of_nonneg_right
      (mul_nonneg (D.gap t).le (T.forward U H hU ht)))
end Table
end C35b.Grid
