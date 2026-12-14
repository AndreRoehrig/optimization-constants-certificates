import C35b.Dyadic
noncomputable section
namespace C35b.Grid
open scoped RealInnerProductSpace
variable {D : Grid} {d a n : ℕ} {i j k : Fin d}
structure Axes (i k j : Fin d) : Prop where
  ik : i < k
  kj : k < j

namespace Table
open Real
variable (T : Table D a n)
def b := -T.u.V n
def c := -T.v.V n
def C := 2+T.b+T.c
def B := T.b^2+T.c^2+T.b+T.c
def Q := √(T.B/T.C)
def w := √((T.b+T.c)/T.B)

theorem bpos : 0 < T.b := neg_pos.mpr T.u.last
theorem cpos : 0 < T.c := neg_pos.mpr T.v.last
theorem Cpos : 0 < T.C := by have := T.bpos; have := T.cpos; unfold C; positivity
theorem Bpos : 0 < T.B := by have := T.bpos; have := T.cpos; unfold B; positivity
theorem Qpos : 0 < T.Q := sqrt_pos.mpr (div_pos T.Bpos T.Cpos)
theorem Qsq : T.Q^2 = T.B/T.C := sq_sqrt (div_pos T.Bpos T.Cpos).le
theorem wsq : T.w^2 = (T.b+T.c)/T.B :=
  sq_sqrt (div_pos (add_pos T.bpos T.cpos) T.Bpos).le

theorem payoff : log ((-T.u.V n-T.v.V n)/2) ≤ 2*log T.Q := by
  rw [← Nat.cast_ofNat (n := 2),← log_pow,T.Qsq]
  change log ((T.b+T.c)/2) ≤ _
  apply log_le_log (div_pos (add_pos T.bpos T.cpos) (by norm_num))
  rw [le_div_iff₀ T.Cpos]
  unfold B C
  linarith [sq_nonneg (T.b-T.c)]

def aux (x y : ℝ) := T.w*((1+T.c)*x-(1+T.b)*y)
def out (x y : ℝ) := -(T.b*x+T.c*y)/T.Q
def vec (i k j : Fin d) (x y : ℝ) :=
  basis i (x+y) + basis k (T.aux x y) + basis j (T.out x y)

theorem gram (x y z t : ℝ) :
    (x+y)*(z+t) + T.aux x y*T.aux z t + T.out x y*T.out z t = T.C*(x*z+y*t) := by
  unfold aux out
  rw [div_mul_div_comm,← sq,T.Qsq]
  rw [mul_mul_mul_comm T.w _ T.w _,← sq,T.wsq]
  have hB := T.Bpos
  have hC := T.Cpos
  field_simp
  unfold B C
  ring

@[simp] theorem vec_zero : T.vec i k j 0 0 = 0 := by simp [vec,aux,out]

theorem vec_sub (x y z t : ℝ) :
    T.vec i k j x y - T.vec i k j z t = T.vec i k j (x-z) (y-t) := by
  rw [vec,vec,vec,add_sub_add_comm,add_sub_add_comm,basis_sub,basis_sub,basis_sub]
  unfold aux out
  congr 3 <;> ring

theorem dot (x y : ℝ) (z : Space d) :
    ⟪T.vec i k j x y,z⟫ = (x+y)*z i + T.aux x y*z k + T.out x y*z j := by
  simp only [vec,inner_add_left,basis_left]

variable (H : Axes i k j)
include H
theorem entry (x y) : T.vec i k j x y i = x+y := by
  simp [vec,basis_other H.ik.ne,basis_other (H.ik.trans H.kj).ne]
theorem side (x y) : T.vec i k j x y k = T.aux x y := by
  simp [vec,basis_other H.ik.ne',basis_other H.kj.ne]
theorem exit (x y) : T.vec i k j x y j = T.out x y := by
  simp [vec,basis_other (H.ik.trans H.kj).ne',basis_other H.kj.ne']
theorem inner (x y z t) :
    ⟪T.vec i k j x y,T.vec i k j z t⟫ = T.C*(x*z+y*t) := by
  rw [T.dot,T.entry H,T.side H,T.exit H,T.gram]

end Table
end C35b.Grid
