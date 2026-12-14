import C35b.Append
noncomputable section
namespace C35b
open Grid Finset
open scoped RealInnerProductSpace
variable {S : List Step} {l h d a n t : ℕ} {U : ℝ} {i k j : Fin d}

def clockRate (S : List Step) (l t : ℕ) := max (1/2) (retain S l t)
theorem rate_min (S : List Step) (l t : ℕ) : 1/2 ≤ clockRate S l t := le_max_left ..
theorem rate_pos (S : List Step) (l t : ℕ) : 0 < clockRate S l t :=
  lt_of_lt_of_le (by norm_num) (rate_min ..)
theorem rate_max (S : List Step) (l t : ℕ) : clockRate S l t ≤ 1 :=
  max_le (by norm_num) (retain_le ..)

def grid (S : List Step) (l : ℕ) : Grid where
  x t := ∑ k ∈ range t, clockRate S l (k+1)
  m t := eta S (t+1)/clockRate S l (t+1)
  lo t := by rw [sum_range_succ,add_sub_cancel_left]; exact rate_min ..
  hi t := by rw [sum_range_succ,add_sub_cancel_left]; exact rate_max ..
  nn _ := div_nonneg (eta_pos ..) (rate_pos ..).le

theorem grid_step (S : List Step) (l t) :
    (grid S l).x (t+1)-(grid S l).x t = clockRate S l (t+1) := by
  simp [grid,sum_range_succ]
theorem grid_mass (S : List Step) (l t) :
    clockRate S l (t+1)*(grid S l).m t = eta S (t+1) :=
  mul_div_cancel₀ _ (rate_pos ..).ne'

structure Block (S : List Step) (l h : ℕ) : Prop where
  pos : 1 ≤ l
  ord : l ≤ h
  len : h ≤ S.length
  keep : 1/2 ≤ retain S l h

namespace Block
variable (H : Block S l h)
include H
theorem kept (ha : l ≤ a) (hat : a ≤ t) (ht : t ≤ h) : 1/2 ≤ retain S a t := by
  have hr := H.keep
  rw [← retain_mul S (ha.trans hat) ht,← retain_mul S ha hat] at hr
  exact hr.trans ((mul_le_of_le_one_right
    (mul_nonneg (retain_pos ..) (retain_pos ..)) (retain_le ..)).trans
    (mul_le_of_le_one_left (retain_pos ..) (retain_le ..)))

theorem rate (ha : l ≤ t) (hb : t ≤ h) : clockRate S l t = retain S l t :=
  max_eq_right (H.kept le_rfl ha hb)

theorem next_rate (ha : l ≤ t) (hb : t < h) :
    beta S (t+1)*clockRate S l t = clockRate S l (t+1) := by
  rw [H.rate ha hb.le,H.rate (by omega) hb,retain_succ S ha,mul_comm]
end Block

namespace Chain
theorem vkick (P : Chain d i) (S : List Step) (t : ℕ) :
    P.V S (t+1) = beta S (t+1) • P.V S t - eta S (t+1) • P.g (P.X S t) := rfl
theorem xdrift (P : Chain d i) (S : List Step) (t : ℕ) :
    P.X S (t+1) = P.X S t + P.V S (t+1) := rfl

theorem release (P : Chain d i) {x y : Space d} (h : P.g x = 0)
    (he : ⟪P.g y,y-x⟫ ≤ 0) : P.g y = 0 := by
  have h1 := P.reserve x y
  have h2 := P.reserve y x
  rw [h,inner_zero_left,zero_sub,norm_neg] at h1
  rw [h,sub_zero,← neg_sub y x,inner_neg_right] at h2
  apply norm_eq_zero.mp
  nlinarith [sq_nonneg (((0 : Space d) i) - (P.g y) i)]

theorem slide (P : Chain d i) {x : Space d} (hx : P.g x = 0) {z : ℝ} (hz : 0 ≤ z) :
    P.g (x+basis i z) = 0 := by
  apply P.release hx
  rw [add_sub_cancel_left,basis_right]
  exact mul_nonpos_of_nonneg_of_nonpos hz (P.push _)
end Chain

abbrev dim (S : List Step) := 2*S.length+3

structure Available (P : Chain d i) (S : List Step) (l t : ℕ) (U : ℝ) : Prop where
  free : Free P
  count : i.val ≤ 2*t
  pos : 0 < U
  reached : 0 ≤ P.X S t i
  at_rest : P.g (P.X S t) = 0
  moving : P.V S t = clockRate S l t • basis i U

def Attain (S : List Step) (l t : ℕ) (U : ℝ) :=
  ∃ (i : Fin (dim S)) (P : Chain (dim S) i), Available P S l t U

theorem Available.next {P : Chain d i} (M : Available P S l t U)
    (H : Block S l h) (ha : l ≤ t) (hb : t < h) : Available P S l (t+1) U := by
  have hv : P.V S (t+1) = clockRate S l (t+1) • basis i U := by
    rw [P.vkick,M.moving,M.at_rest,smul_zero,sub_zero,smul_smul,H.next_rate ha hb]
  refine ⟨M.free,by have := M.count; omega,M.pos,
    M.reached.trans (P.mono S (Nat.le_succ _)),?_,hv⟩
  have he : clockRate S l (t+1) • basis i U = basis i (clockRate S l (t+1)*U) := by
    ext j; simp [basis_apply]
  rw [P.xdrift,hv,he]
  exact P.slide M.at_rest (mul_nonneg (rate_pos ..).le M.pos.le)

theorem Attain.later (M : Attain S l t U) (H : Block S l h)
    (ha : l ≤ t) (ht : t ≤ n) (hb : n ≤ h) : Attain S l n U := by
  induction n,ht using Nat.le_induction with
  | base => exact M
  | succ n hn ih =>
    obtain ⟨i,P,hP⟩ := ih (by omega)
    exact ⟨i,P,hP.next H (by omega) hb⟩
end C35b
