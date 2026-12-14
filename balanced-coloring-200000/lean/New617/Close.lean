module
public import New617.Arrival
@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA.Model.Frame.State
set_option maxHeartbeats 1600000
variable {V : Type*} [Fintype V] {M : Model V} {r : ℕ} {u : Setup} {F : M.Frame u r} (s : F.State)

/-- Divide a missing edge between its endpoints according to their credits. -/
lemma payRow (i) (single : ∀ x ∈ s.row i, s.total x < M.miss (s.row i) x →
    M.miss (s.row i) x < u.σ)
    (both : ∀ x ∈ s.row i, ∀ y ∈ s.row i, ¬touch M.G x y →
      s.total x < M.miss (s.row i) x → s.total y < M.miss (s.row i) y →
      u.σ ≤ s.total x+s.total y) :
    M.W (s.row i) / 2 ≤ M.ρ * ∑ x ∈ s.row i, s.total x := by
  let T := s.row i
  let w := fun x => if s.total x < M.miss T x then s.total x/u.σ else 1
  let pay := fun x y => w x*(1-M.cl x y)
  have nn (x) : 0 ≤ w x := by
    unfold w;split
    · exact div_nonneg (s.total_nn x) u.sp.le
    exact zero_le_one
  have per (x) (hx : x ∈ T) : (∑ y ∈ T, pay x y)*M.ρ ≤ s.total x := by
    unfold pay
    rw [← mul_sum,mul_comm _ M.ρ,mul_left_comm,← M.miss_sum]
    by_cases h : s.total x < M.miss T x
    · have a := mul_le_mul_of_nonneg_left (single x hx h).le (nn x)
      simpa [w,h,u.sp.ne'] using a
    simpa [w,h] using le_of_not_gt h
  have cover (x) (hx : x ∈ T) (y) (hy : y ∈ T) :
      1-M.cl x y ≤ pay x y + pay y x := by
    unfold pay
    rw [M.clsym y x]
    by_cases t : touch M.G x y
    · simp [cl,t]
    have g : 1 ≤ w x + w y := by
      by_cases a : s.total x < M.miss T x
      · by_cases b : s.total y < M.miss T y
        · simp only [w,ite_eq_left a,ite_eq_left b,← add_div]
          exact (one_le_div u.sp).mpr (both x hx y hy t a b)
        have wy : w y = 1 := ite_eq_right b
        rw [wy]; exact le_add_of_nonneg_left (nn x)
      have wx : w x = 1 := ite_eq_right a
      rw [wx]; exact le_add_of_nonneg_right (nn y)
    simpa [cl,t] using g
  have a := sum_le_sum fun x hx => sum_le_sum (cover x hx)
  rw [show (∑ x ∈ T, ∑ y ∈ T, (pay x y + pay y x)) = 2*(∑ x ∈ T, ∑ y ∈ T, pay x y) by
    simp only [sum_add_distrib];rw [sum_comm (f:=fun x y => pay y x),two_mul]] at a
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at a
  have b := sum_le_sum per
  rw [← sum_mul] at b
  change M.W T / 2 ≤ M.ρ * ∑ x ∈ T, s.total x
  unfold Model.W mass rect
  linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg M.ρ),
    mul_le_mul_of_nonneg_left b M.pos.le]

theorem close (single : ∀ i ∈ s.U, ∀ x ∈ s.row i, s.total x < M.miss (s.row i) x →
    M.miss (s.row i) x < u.σ)
    (both : ∀ i ∈ s.U, ∀ x ∈ s.row i, ∀ y ∈ s.row i, ¬touch M.G x y →
      s.total x < M.miss (s.row i) x → s.total y < M.miss (s.row i) y →
      u.σ ≤ s.total x+s.total y) : False :=
  M.finishSum s.U s.row s.arrive s.price F.hn F.rate
    (by rw [U,card_disjSum,s.count]) s.cover s.sep (fun i _ => s.outside i) F.floor.base
    (fun i _ => s.good i) s.allowed (fun i hi => s.payRow i (single i hi) (both i hi))
end CaseA.Model.Frame.State
