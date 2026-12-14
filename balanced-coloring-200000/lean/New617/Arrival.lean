module
public import Cutoff298.Credits
public import Cutoff298.FinishSum
@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA.Model.Frame.State
set_option maxHeartbeats 1600000
variable {V : Type*} [Fintype V] {M : Model V} {r : ℕ} {u : Setup} {F : M.Frame u r} (s : F.State)

lemma count : F.L.card+s.J.card=r := by rw [s.card,F.count]
lemma total_nn (x) : 0 ≤ s.total x := sum_nonneg fun i _ => s.credit_nn i x
def slack (i) := M.W (s.H i)/2-(1-M.ρ)*(M.mass (s.H i)-1)
lemma limit {T : Finset (Finset V)} (sub : T ⊆ s.J) :
    (∑ i ∈ T, s.slack i) ≤ u.U+(1-M.ρ)*u.η := by
  have total : ∑ j ∈ s.J, M.mass (s.H j) = M.mass F.Y := by
    simp only [mass,← mul_sum,← Nat.cast_sum,← card_biUnion s.rows.sep,s.rows.cover]
  refine (sum_le_sum_of_subset_of_nonneg (f:=s.slack) sub (fun j _ _ =>
    sub_nonneg.mpr (F.floor.base (s.H j)))).trans ?_
  unfold slack
  rw [sum_sub_distrib,← sum_div,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,total,s.card]
  have a := mul_le_mul_of_nonneg_left F.lo (show 0 ≤ 1-M.ρ by linarith [M.small])
  linarith only [a,s.cost]

lemma short {i} (hi : i ∈ s.J) : s.slack i ≤ u.U+(1-M.ρ)*u.η := by
  simpa using s.limit (singleton_subset_iff.mpr hi)
lemma squeeze {T : Finset (Finset V)} (sub : T ⊆ s.J) :
    (T.card:ℝ)-u.minus ≤ ∑ i ∈ T, M.mass (s.H i) := by
  have h := s.limit sub
  unfold slack at h
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  have n := sum_nonneg (s:=T) (f:=fun i => M.W (s.H i)/2) (fun i _ =>
    div_nonneg (M.nonW _) (by norm_num))
  have p : 0 < 1-M.ρ := by linarith [M.small]
  apply le_of_mul_le_mul_left _ p
  linarith only [h,n,u.pp',mul_le_mul_of_nonneg_left F.hρ u.pp.le,
    mul_le_mul_of_nonneg_left u.pm p.le]
lemma low {i} (hi : i ∈ s.J) : 1-u.minus ≤ M.mass (s.H i) := by
  simpa using s.squeeze (singleton_subset_iff.mpr hi)
lemma twice {i j} (hi : i ∈ s.J) (hj : j ∈ s.J) (ne : i ≠ j) :
    2-u.minus ≤ M.mass (s.H i) + M.mass (s.H j) := by
  have t := s.squeeze (T:={i,j}) (insert_subset hi (singleton_subset_iff.mpr hj))
  norm_num [ne] at t
  linarith only [t]
lemma few {i} (hi : i ∈ s.J) : M.W (s.H i) ≤ 2*u.U :=
  (single_le_sum (f:=fun i => M.W (s.H i)) (fun _ _ => M.nonW _) hi).trans s.cost
lemma high {i} (hi : i ∈ s.J) : M.mass (s.H i) ≤ 1+u.plus := by
  apply le_of_mul_le_mul_left _ (show 0 < 1-M.ρ by linarith [M.small])
  linarith only [F.floor.base (s.H i),s.few hi,u.pp',mul_le_mul_of_nonneg_left F.hρ u.pp.le]

lemma lightCost (i) (hi : i ∈ F.L) :
    M.mass (s.arrive (.inl i)) ≤ u.q := by
  by_contra! a
  obtain ⟨A,sub,lo,up⟩ := M.slice _ u.qp.le a
  have t := M.influx F.floor.base ((s.outside (.inl i)).mono (F.inc i hi) sub)
    (c:=u.lam) (fun _ h => (mem_filter.mp (sub h)).2.2)
  rw [M.clique_W (F.clq i hi)] at t
  change M.mass A*(1-M.mass (F.C i)+u.lam-M.ρ/2-M.mass A/2) ≤ 0/2-(1-M.ρ)*(M.mass (F.C i)-1) at t
  have n : 0 < u.lam - eps - u.q/2 := by
    by_contra! z
    linarith only [u.qfull,mul_nonpos_of_nonneg_of_nonpos u.qp.le z,
      mul_le_mul_of_nonneg_right (show u.q ≤ 1 by
        linarith only [u.qsmall,show 0 < eps by norm_num [eps]]) u.ap.le]
  have e : 1-M.mass (F.C i) ≤ u.a := F.a1 hi
  have h : 0 ≤ 1-M.mass (F.C i) := F.a0 hi
  have b := mul_nonneg (sub_nonneg.mpr lo.le) (show
    0 ≤ 1-M.mass (F.C i)+u.lam-M.ρ/2-M.mass A/2 by linear_combination h + up/2 + F.hρ + n)
  have k : 0 ≤ 1-u.q := by linarith only [u.qsmall,show 0 < eps by norm_num [eps]]
  have z : (0:ℝ) < 0 := by
    have := u.qp
    have := M.pos
    linear_combination t + b + u.q/2 * up + u.q * F.hρ + M.ρ*h + (1-u.q)*e + u.qfull
  exact (lt_irrefl _) z

lemma heavyCost (i) (hi : i ∈ s.J) :
    M.mass (s.arrive (.inr i)) ≤ 2*(u.γ-(M.mass (s.H i)-1))-M.ρ := by
  let z := M.mass (s.H i)-1
  have hi' : z ≤ u.plus := by unfold z;linarith only [s.high hi]
  have g : 0 < 2*(u.γ-z)-eps := by linear_combination 2*hi' + 2*u.gu
  have pp : 0 < u.σ-eps/2 := by
    have l : 0 < 2*(u.γ+u.η)-eps := by linear_combination 2*u.ep + 2*u.gu + 2*u.pp
    by_contra! b
    linarith only [u.gain,u.mu,u.ep,mul_nonpos_of_nonneg_of_nonpos l.le b]
  by_contra! a
  obtain ⟨A,sub,lo,up⟩ := M.slice _ (by linarith only [g,F.hρ]) a
  have t := M.influx F.floor.base ((s.outside (.inr i)).mono_right sub)
    (c:=u.σ+u.γ) (fun _ h => (mem_filter.mp (sub h)).2.2)
  change M.mass A*(1-M.mass (s.H i)+(u.σ+u.γ)-M.ρ/2-M.mass A/2) ≤ s.slack i at t
  have b : (2*(u.γ-z)-eps)*(u.σ-eps/2) ≤ s.slack i :=
    (mul_le_mul (by unfold z;linarith only [lo,F.hρ])
      (by linear_combination up/2 + F.hρ/2) pp.le (M.mass_nn _)).trans t
  rcases le_total z (-u.η) with h|h
  · linarith only [b,s.short hi,u.gain,mul_nonneg M.pos.le u.ep.le,
      mul_le_mul_of_nonneg_right h pp.le]
  have e : s.slack i ≤ u.U-(1-M.ρ)*z := by unfold slack z;linarith only [s.few hi]
  have m : 0 ≤ 1-M.ρ-2*(u.σ-eps/2) := by linear_combination F.hρ + 2*u.shalf
  linarith only [e,b,u.gain,mul_nonneg m (sub_nonneg.mpr h),mul_nonneg M.pos.le u.ep.le]

lemma allowed (i) (hi : i ∈ s.U) (x) (hx : x ∈ s.arrive i) :
    s.price i x + M.miss (s.row i) x + (M.mass (s.arrive i)-M.ρ)/2 ≤ 1-M.ρ := by
  cases i with
  | inl i =>
    have h := inl_mem_disjSum.mp hi
    change M.deg (F.C i) x-u.ξ + (M.mass (F.B i)-M.deg (F.B i) x) + _ ≤ _
    have b : 1-M.mass (F.C i) ≤ u.a := F.a1 h
    have a : M.mass (F.B i) ≤ M.mass (F.C i) + (1-M.mass (F.C i))*u.P := F.more i h
    have c := mul_le_mul_of_nonneg_right b (sub_nonneg.mpr u.pmin)
    have d : M.deg (F.C i) x ≤ M.deg (F.B i) x := M.deg_mono (F.inc i h) x
    linear_combination (s.lightCost i h)/2 + u.cred + a + d + F.hρ + M.pos/2 + c
  | inr j =>
    change M.deg (s.H j) x-u.γ + (M.mass (s.H j)-M.deg (s.H j) x) + _ ≤ _
    linarith only [s.heavyCost j (inr_mem_disjSum.mp hi)]
end CaseA.Model.Frame.State
