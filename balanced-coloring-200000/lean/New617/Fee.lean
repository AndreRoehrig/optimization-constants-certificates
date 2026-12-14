module
public import New617.Special
@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA.Model.Frame
set_option maxHeartbeats 1600000
variable {V : Type*} [Fintype V] {M : Model V} {r : ℕ} {u : Setup} (F : M.Frame u r)

variable {F} {s : Scale} {O : Finset V} {B : V → Finset V} {j : ℝ}
namespace Route
variable (p : F.Route s O B)
lemma blocked (fit : Fits s u.a u.m u.w u.V u.p u.A u.N j 1)
    (state : F.State) {x : V}
    (h : ∀ i ∈ O, M.deg (F.C i \ B i) x ≤ state.remaining i x) :
    M.ρ * F.hit p.sumP x ≤ s.M * state.budget x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (state.remaining_sum x) fit.mp.le)
  unfold hit hits
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have vanish (y) (a : ¬ (i ∈ O ∧ y ∉ B i)) : p.sumP i y = 0 := by
    refine sum_eq_zero fun z _ => mul_eq_zero_of_right _ ?_
    by_contra n
    exact a ⟨(p.src z i y n).1,(p.src z i y n).2.2.2⟩
  by_cases io : i ∈ O
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i io) fit.mp.le)
    rw [deg,mul_left_comm s.M,sdiff_eq_filter,sum_filter,mul_sum _ _ s.M]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun y hy => ?_) M.pos.le
    by_cases a : y ∈ B i
    · simp [a,vanish y (by simp [a])]
    simp only [a,not_false_eq_true,↓reduceIte]
    have l : p.sumP i y ≤ F.load s i := by simpa [io,sumP,mix] using p.col i hi y hy
    rw [M.clsym y]
    exact mul_le_mul_of_nonneg_right (l.trans (F.load_bounds fit hi).2) (cl0 ..)
  have z (y) := vanish y (fun m => io m.1)
  simp only [avg,z,zero_mul,sum_const_zero,mul_zero]
  exact mul_nonneg fit.mp.le (state.remaining_nn ..)

lemma totalFee (fit : Fits s u.a u.m u.w u.V u.p u.A u.N j 1)
    (state : F.State) (R S : Finset V) {z f : ℝ} (fp : 0 < f)
    (high : u.θ ≤ z) (cheap : ∑ x ∈ R, state.total x ≤ z)
    (h : ∀ i ∈ O, ∀ x ∈ R, M.deg (F.C i \ B i) x ≤ state.remaining i x) :
    M.ρ * (∑ y ∈ F.Y, p.t y * p.fee R (F.specialLaw S R f) y) ≤
      F.specialCost S (F.active s O)/f + s.M*(z-u.θ) := by
  let q := F.specialLaw S R f
  let v := F.uniform (mark S)
  let w := F.uniform (F.active s O)
  have a : (∑ y ∈ F.Y, p.t y * F.hit q y) ≤
      M.ρ/f * (∑ y ∈ F.Y, F.hit v y) := by
    rw [mul_sum]
    refine sum_le_sum fun y _ => (mul_le_of_le_one_left (F.hit_pos (F.lawNN S R fp) y)
      (p.th y)).trans ?_
    rw [← F.hit_mul]
    exact F.hit_le (F.lawSmall S R fp) y
  have b : (∑ y ∈ F.Y, p.t y * F.link (p.π y) q) ≤ M.ρ/f * F.link v w := by
    rw [← F.link_mix,F.swap,← F.link_mul]
    exact F.link_le (F.lawNN S R fp) p.positive (F.lawSmall S R fp) p.limit
  have c : M.ρ * (∑ y ∈ F.Y, p.t y * ∑ x ∈ R, F.hit (p.π y) x) ≤ s.M*(z-u.θ) := by
    have n : (∑ x ∈ R, state.budget x) ≤ z-u.θ := by
      have d := Residual617.sum_after_blocking R state.total
        (fun x _ => state.total_nn x) u.θp.le cheap
      rw [max_eq_left (sub_nonneg.mpr high)] at d
      exact d
    refine le_trans ?_ (mul_le_mul_of_nonneg_left n fit.mp.le)
    simp only [mul_sum]
    rw [sum_comm (s:=F.Y)]
    refine sum_le_sum fun x hx => ?_
    have l := p.blocked fit state (x:=x) (fun i hi => h i hi x hx)
    simpa only [sumP,F.hit_mix,mul_sum] using l
  change M.ρ * (∑ y ∈ F.Y, p.t y * p.fee R q y) ≤ M.ρ^2*((∑ y ∈ F.Y, F.hit v y) +
    F.link v w)/f + _
  simp only [fee,mul_add,sum_add_distrib]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left a M.pos.le)
    (mul_le_mul_of_nonneg_left b M.pos.le)) c).trans_eq ?_
  ring

lemma spend (fit : Fits s u.a u.m u.w u.V u.p u.A u.N j 1)
    (state : F.State) {S : Finset V} (sub : S ⊆ F.L) (sz : (S.card:ℝ) ≤ j) (dis : Disjoint S O)
    (C : ℝ) (neg : 2*u.U+(u.η+u.a*(s.Q u.x+j))^2+eps*s.T u.x^2 ≤ 2*C)
    (pos : 2*u.U+u.x^2+eps*s.T u.x^2 ≤ 2*C) :
    ((∑ i ∈ state.J, M.cross (state.H i) (F.Y \ state.H i)) + p.charge)/2 +
      F.specialCost S (F.active s O) ≤ C ∧ 0 ≤ F.specialCost S (F.active s O) := by
  let w := F.active s O
  let a := fun i => mark S i + w i
  have val (i) (hi : i ∈ F.L) : a i ∈ Set.Icc (0:ℝ) 1 := by
    have bd := F.load_bounds fit hi
    have m : s.M ≤ 1 := by simpa using fit.cap
    by_cases h : i ∈ S
    · have x : i ∉ O := disjoint_left.mp dis h
      simp [a,mark,h,w,active,x]
    by_cases x : i ∈ O
    · simpa [a,mark,h,w,active,x] using And.intro bd.1 (bd.2.trans m)
    simp [a,mark,h,w,active,x]
  have bounds := F.loads fit zero_lt_one state.dx u.xp.le
  have up : (∑ i ∈ F.L, w i) ≤ ∑ i ∈ F.L, F.load s i := by
    refine sum_le_sum fun i hi => ?_
    unfold w active;split
    · exact le_rfl
    exact (F.load_bounds fit hi).1
  have eq : ∑ i ∈ F.L, a i = (S.card:ℝ)+ ∑ i ∈ F.L, w i := by
    simp only [a,sum_add_distrib,F.markSum sub]
  have t := F.errorBound val (Q:=s.Q u.x+j) (T:=s.T u.x) (b:=2*C-2*u.U)
    (by linarith only [sz,eq,up,bounds.1]) (by linarith only [sz,eq,up,bounds.2])
    (by linarith only [neg]) (by linarith only [pos]) state.dx
  unfold a at t
  rw [← F.addCost] at t
  have l : M.ρ^2 * F.link (F.uniform (mark S)) (F.uniform (mark S)) ≥ 0 :=
    mul_nonneg (sq_nonneg _) (F.link_pos (F.markNN S) (F.markNN S))
  have b : 0 ≤ F.duo S := div_nonneg l (by norm_num)
  have c : p.charge ≤ M.interaction F.Y F.C F.L w := by
    simpa only [one_mul] using p.frac (c:=1) le_rfl
  have h := M.row_cross state.rows state.cost
  rw [state.card] at h
  have wn : F.valid (F.uniform w) := fun i hi x hx => (p.positive i hi x hx).trans (p.limit i hi x hx)
  constructor
  · unfold beta at t
    unfold w at c t
    linarith only [t,b,c,h]
  exact mul_nonneg (sq_nonneg _) (add_nonneg (sum_nonneg fun _ _ => F.hit_pos (F.markNN S) _)
    (F.link_pos (F.markNN S) wn))
end Route
end CaseA.Model.Frame
