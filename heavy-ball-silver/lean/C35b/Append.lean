import C35b.Field
noncomputable section
namespace C35b.Grid
open scoped RealInnerProductSpace
variable {D : Grid} {d a n : ℕ} {i j k : Fin d}

theorem coord_sq (z : Space d) (i : Fin d) : (z i)^2 ≤ ‖z‖^2 := by
  have h := norm_sub_sq_real z (basis i (z i))
  rw [norm_basis,sq_abs,basis_right] at h
  linarith [sq_nonneg ‖z - basis i (z i)‖]

structure Free (P : Chain d i) : Prop where
  fresh : ∀ l, i < l → P.x l = 0 ∧ ∀ x, P.g x l = 0

namespace Table.Field
variable {T : Table D a n} {X : Space d} {U : ℝ} (F : Field T i k j X U)

theorem before (ha : a ≤ n) : F.G X = 0 := by
  simpa [(T.start i k j X U).1,(T.grad_zero i k j U).1] using F.matchG a le_rfl ha

theorem nonneg (ha : a ≤ n) (x) : 0 ≤ F.F x := by
  simpa [F.before ha,F.base] using (F.support.support (by norm_num) X x)

theorem dormant (H : Axes i k j) (ha : a ≤ n) {x : Space d} (hi : x i ≤ X i)
    (hk : x k = X k) (hj : x j = X j) : F.F x = 0 ∧ F.G x = 0 := by
  have h := F.support x X
  rw [F.before ha,F.base,sub_zero,cone_dot (F.cone _) H] at h
  simp only [PiLp.sub_apply,hk,hj,sub_self,mul_zero,add_zero] at h
  have hu := mul_nonneg (F.cone x).1 (sub_nonneg.mpr hi)
  have hh := F.nonneg ha x
  constructor
  · linarith [sq_nonneg ‖F.G x‖]
  · exact norm_eq_zero.mp (by nlinarith)

variable (P : Chain d i) (H : Axes i k j) (hf : Free P)
include H hf
theorem reserve (x y : Space d) :
    P.f x+F.F x + ⟪P.g x+F.G x,y-x⟫ + ‖P.g x+F.G x-(P.g y+F.G y)‖^2/2+
    ((P.g x+F.G x) j-(P.g y+F.G y) j)^2/2 ≤ P.f y+F.F y := by
  have hk := (hf.fresh k H.ik).2
  have hj := (hf.fresh j (H.ik.trans H.kj)).2
  have h0 (t) : ⟪F.G t,P.g x-P.g y⟫ = F.G t i*(P.g x i-P.g y i) := by
    rw [cone_dot (F.cone _) H]
    simp [hk,hj]
  have hs := coord_sq (F.G x-F.G y) j
  rw [PiLp.sub_apply] at hs
  rw [inner_add_left,add_sub_add_comm,norm_add_sq_real,real_inner_comm (F.G x-F.G y),
    inner_sub_left,h0,h0]
  simp only [PiLp.add_apply,hj,zero_add]
  linarith [F.support x y,P.reserve x y,sq_nonneg (P.g x i-P.g y i-(F.G x i-F.G y i)),
    sq_nonneg ‖F.G x-F.G y‖,
    show (F.G x i-F.G y i)^2 ≤ ‖F.G x-F.G y‖^2 from coord_sq _ i]

def append (P : Chain d i) (H : Axes i k j) (hf : Free P) (ha : a ≤ n)
    (hs : 0 ≤ X i) (hk : X k = 0) (hj : X j = 0) : Chain d j where
  x := P.x
  start := P.start
  f y := P.f y+F.F y
  g y := P.g y+F.G y
  reserve := F.reserve P H hf
  zero := by
    rw [P.zero,zero_add]
    exact (F.dormant H ha hs hk.symm hj.symm).1
  nonneg y := add_nonneg (P.nonneg y) (F.nonneg ha y)
  push y := by
    rw [PiLp.add_apply,(hf.fresh j (H.ik.trans H.kj)).2,zero_add]
    exact (F.cone y).2.1
end Table.Field
end C35b.Grid
