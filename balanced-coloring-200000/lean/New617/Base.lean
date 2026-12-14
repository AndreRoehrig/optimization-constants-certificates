module
public import New617.Energy
@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA.Model.Frame
set_option maxHeartbeats 1600000
variable {V : Type*} [Fintype V] {M : Model V} {r : ℕ} {u : Setup} (F : M.Frame u r)

omit [Fintype V] in
private lemma quad (a b c : ℝ) (p : 0 ≤ a) {x z : ℝ} (lo : x ≤ z) (hi : z ≤ 1)
    (l : a*x^2+b*x+c < 0) (h : a*1^2+b*1+c < 0) : a*z^2+b*z+c < 0 := by
  rcases lo.eq_or_lt with rfl|lt
  · exact l
  have t := mul_neg_of_neg_of_pos h (sub_pos.mpr lt)
  have s := mul_nonpos_of_nonpos_of_nonneg l.le (sub_nonneg.mpr hi)
  have v := mul_nonneg (mul_nonneg p (sub_nonneg.mpr lo))
    (mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (lo.trans hi)))
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr (lo.trans hi))
  linarith only [t,s,v]

omit [Fintype V] in
lemma interval {z : ℝ} (lo : u.x ≤ z) (hi : z ≤ 1)
    (a b : ℝ)
    (l : 2*((a*u.x+b)^2+eps*u.base.T u.x^2) < (6.1-2)*(2*u.x-u.x^2-eps*u.K*(u.K+1)))
    (h : 2*((a*1+b)^2+eps*u.base.T 1^2) < (6.1-2)*(1-eps*u.K*(u.K+1))) :
    2*((a*z+b)^2+eps*u.base.T z^2) < (6.1-2)*(2*z-z^2-eps*u.K*(u.K+1)) := by
  unfold Scale.T at *
  have e : 0 < eps := by norm_num [eps]
  have k := quad (2*(a^2+eps*u.base.c^2)+(6.1-2))
    (4*(a*b+eps*u.base.c*u.base.t)-2*(6.1-2))
    (2*(b^2+eps*u.base.t^2)+(6.1-2)*eps*u.K*(u.K+1))
    (by positivity) lo hi (by linarith only [l]) (by linarith only [h])
  linarith only [k]

lemma baseMoment (p : F.Route u.base F.L (fun _ => ∅)) {z : ℝ}
    (lo : F.d ≤ z) (nn : 0 ≤ z) (b : ℝ)
    (neg : ((u.a*6.1*u.base.Q z) - F.d)^2 + eps*u.base.T z^2 ≤ b ∨
      (0 ≤ F.d ∧ (u.a*6.1*u.base.Q z)^2 + eps*u.base.T z^2 ≤ b))
    (pos : 0 ≤ F.d → z^2 + eps*u.base.T z^2 ≤ b) :
    6.1*p.charge ≤ F.beta + b := by
  let q := fun i => 6.1*F.active u.base F.L i
  have val (i) (hi : i ∈ F.L) : q i ∈ Set.Icc (0:ℝ) 1 := by
    have bd := F.load_bounds u.fg hi
    simp only [q,active,ite_eq_left hi]
    exact ⟨mul_nonneg (by norm_num) bd.1,
      (mul_le_mul_of_nonneg_left bd.2 (by norm_num : (0:ℝ) ≤ 6.1)).trans u.fg.cap⟩
  have eq : ∑ i ∈ F.L, q i = 6.1*(∑ i ∈ F.L, F.load u.base i) := by
    rw [mul_sum];exact sum_congr rfl fun i hi => by simp [q,active,hi]
  have ll := F.loads u.fg (by norm_num) lo nn
  obtain ⟨b0,n,g⟩ := F.moment val (Q:=6.1*u.base.Q z) (T:=u.base.T z)
    (by rw [eq]; exact mul_le_mul_of_nonneg_left ll.1 (by norm_num))
    (by rw [eq];simpa using ll.2)
  refine (p.frac (by norm_num : (1:ℝ) ≤ 6.1)).trans (b0.trans ?_)
  rcases le_total F.d (∑ i ∈ F.L, q i*F.a i) with m|m
  · rcases neg with a|⟨o,a⟩
    · have x := pow_le_pow_left₀ (sub_nonneg.mpr m) (sub_le_sub_right g F.d) 2
      rw [← mul_assoc,sub_sq_comm] at x;rw [add_assoc];exact add_le_add_right ((add_le_add_left x _).trans a) _
    have x := pow_le_pow_left₀ (sub_nonneg.mpr m) ((sub_le_self _ o).trans g) 2
    rw [← mul_assoc,sub_sq_comm] at x;rw [add_assoc];exact add_le_add_right ((add_le_add_left x _).trans a) _
  have x := pow_le_pow_left₀ (sub_nonneg.mpr m) ((sub_le_self _ n).trans lo) 2
  linarith only [x,pos (n.trans m)]

lemma major (p : F.Route u.base F.L (fun _ => ∅)) (hb : F.beta ≤ 2*p.charge) :
    F.d ≤ u.x := by
  by_contra! h
  have d0 := u.xp.le.trans h.le
  have d1 : F.d ≤ 1 := F.hi
  have a := interval h.le d1 1 0 (by simpa using u.bx) (by simpa using u.b1)
  have b := interval h.le d1 (u.a*6.1*u.base.b) (u.a*6.1*u.base.q)
    (by have v := u.bx'; unfold Scale.Q at v;linarith only [v])
    (by have v := u.b1'; unfold Scale.Q at v;linarith only [v])
  have t := F.baseMoment p le_rfl d0
    (max (F.d^2+eps*u.base.T F.d^2) ((u.a*6.1*u.base.Q F.d)^2+eps*u.base.T F.d^2))
    (.inr ⟨d0,le_max_right ..⟩) (fun _ => le_max_left ..)
  have c := (F.floor.int F.Y F.k F.kpos (by have := F.count;omega)
    F.d (by unfold d; ring)).2
  have small := mul_le_mul (mul_le_mul F.hρ F.high (Nat.cast_nonneg _) (show 0 ≤ eps by norm_num [eps]))
    (add_le_add_left F.high 1) (by positivity) (by have := u.kp;unfold eps;positivity)
  have z : 2*F.d-F.d^2-eps*u.K*(u.K+1) ≤ F.beta := by
    unfold beta
    linarith only [small,c,mul_nonneg (mul_nonneg M.pos.le (Nat.cast_nonneg F.k)) (sub_nonneg.mpr d1)]
  rcases max_choice (F.d^2+eps*u.base.T F.d^2)
    ((u.a*6.1*u.base.Q F.d)^2+eps*u.base.T F.d^2) with e|e
  · rw [e] at t;norm_num at a t z;linarith only [z,a,t,hb]
  rw [e] at t;unfold Scale.Q at t;norm_num at b t z;linarith only [z,b,t,hb]

structure State where
  J : Finset (Finset V)
  H : Finset V → Finset V
  rows : Rows F.Y J H
  card : J.card = F.k
  cost : (∑ i ∈ J, M.W (H i)) ≤ 2*u.U
  move : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ x ∈ H i, M.miss (H i) x ≤ M.miss (H j) x
  top : F.beta ≤ u.β
  dx : F.d ≤ u.x

theorem state : Nonempty F.State := by
  obtain ⟨p⟩ := F.route (O:=F.L) (B:=fun _ => ∅) u.fg Subset.rfl (by simp [mass,u.v0])
  have cap := p.packed u.d0 rfl
  have cap' : p.price.Cap F.Y (fun _ => 0) F.k := by
    intro I hi ind
    simpa only [sum_const_zero,sub_zero] using cap I hi ind
  have hb : F.beta ≤ 2*p.charge := by
    have b := cap'.potential (fun _ => le_rfl)
    simp only [pot,sum_const_zero,mul_zero,sub_zero] at b
    rw [p.baseEq u.d0]
    change M.phi F.Y - 2*M.ρ^2*rect p.price.cost F.Y F.Y ≤ F.k at b
    unfold beta; linarith only [b]
  have dx := F.major p hb
  have bd : 6.1*p.charge ≤ F.beta + 2*u.U := by
    rcases le_total 0 F.d with d|d
    · exact F.baseMoment p dx u.xp.le _ (.inr ⟨d,u.upos'⟩) (fun _ => u.upos)
    apply F.baseMoment p d le_rfl
    · left
      have lo : -u.η ≤ F.d := F.lo
      have n := mul_nonneg (mul_nonneg u.ap.le (by norm_num : (0:ℝ) ≤ 6.1))
        (show 0 ≤ u.base.Q 0 by simpa [Scale.Q] using u.fg.qp)
      have z := pow_le_pow_left₀ (sub_nonneg.mpr (d.trans n))
        (show u.a*6.1*u.base.Q 0-F.d ≤ u.η+u.a*6.1*u.base.Q 0 by linarith only [lo]) 2
      linarith only [z,u.uneg]
    intro _
    have nn : 0 ≤ u.base.T 0 := by simpa [Scale.T] using u.fg.tp
    have n := pow_le_pow_left₀ nn (show u.base.T 0 ≤ u.base.T u.x by
      unfold Scale.T; linarith only [mul_pos u.fg.cp u.xp]) 2
    linarith only [u.upos,sq_nonneg u.x,mul_le_mul_of_nonneg_left n (by norm_num [eps] : 0 ≤ eps)]
  have top : F.beta ≤ u.β := by linarith only [hb,bd,u.bet]
  rw [p.baseEq u.d0] at bd
  unfold d at dx
  unfold beta at bd
  obtain ⟨P,pack,cheap⟩ := p.price.penalized F.Y F.kpos cap
    (show M.mass F.Y ≤ F.k+0.043 by linarith only [dx,u.xp']) u.err
    (show (F.k:ℝ)-2*u.U ≤ M.phi F.Y - 6.1*M.ρ^2*rect p.price.cost F.Y F.Y by linarith only [bd])
  obtain ⟨H,rows,cost,move⟩ := M.minimize pack (U:=u.U) ((sum_le_sum fun S _ =>
    le_add_of_nonneg_left (sq_nonneg (1-p.price.mass S))).trans cheap)
  exact ⟨⟨P,H,rows,pack.count,cost,move,top,dx⟩⟩
end CaseA.Model.Frame
