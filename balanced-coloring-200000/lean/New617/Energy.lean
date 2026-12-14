module
public import New617.Penalty
@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA.Model.Frame
set_option maxHeartbeats 1600000
variable {V : Type*} [Fintype V] {M : Model V} {r : ℕ} {u : Setup} (F : M.Frame u r)

lemma moment {q : V → ℝ} (h : ∀ i ∈ F.L, q i ∈ Set.Icc (0:ℝ) 1)
    {Q T : ℝ} (hq : (∑ i ∈ F.L, q i) ≤ Q) (ht : F.k + (∑ i ∈ F.L, q i) ≤ T) :
    M.interaction F.Y F.C F.L q ≤ F.beta +
        (F.d - ∑ i ∈ F.L, q i*F.a i)^2 + eps*T^2 ∧
      (0 ≤ ∑ i ∈ F.L, q i*F.a i) ∧ (∑ i ∈ F.L, q i*F.a i) ≤ u.a*Q := by
  have a := M.weighted F.floor F.Y F.k F.d (by unfold d;ring) F.C F.L q F.kpos
    (by rw [add_comm,F.count]) F.clq F.outside F.csep h
  have n := sum_nonneg (s:=F.L) (f:=q) fun i hi => (h i hi).1
  have t := add_nonneg (Nat.cast_nonneg (α:=ℝ) F.k) n
  refine ⟨a.trans (add_le_add_right ?_ _),sum_nonneg (fun i hi =>
    mul_nonneg (h i hi).1 (F.a0 hi)),?_⟩
  · exact (mul_le_mul_of_nonneg_left ((sub_le_self _ (Nat.cast_nonneg _)).trans
      (pow_le_pow_left₀ t ht 2)) M.pos.le).trans (mul_le_mul_of_nonneg_right F.hρ (sq_nonneg _))
  rw [mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hq u.ap.le)
  rw [sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (F.a1 hi) (h i hi).1

lemma errorBound {q : V → ℝ} (h : ∀ i ∈ F.L, q i ∈ Set.Icc (0:ℝ) 1)
    {Q T b : ℝ} (hq : (∑ i ∈ F.L, q i) ≤ Q) (ht : F.k + (∑ i ∈ F.L, q i) ≤ T)
    (neg : (u.η + u.a*Q)^2 + eps*T^2 ≤ b) (pos : u.x^2 + eps*T^2 ≤ b)
    (dx : F.d ≤ u.x) :
    M.interaction F.Y F.C F.L q ≤ F.beta + b := by
  obtain ⟨a,n,w⟩ := F.moment h hq ht
  have lo : -u.η ≤ F.d := F.lo
  rcases le_total F.d (∑ i ∈ F.L, q i*F.a i) with m|m
  · have z := pow_le_pow_left₀ (sub_nonneg.mpr m) (sub_le_iff_le_add.mpr
      (show (∑ i ∈ F.L, q i*F.a i) ≤ u.η + u.a*Q + F.d by linarith only [w,lo])) 2
    linarith only [z,a,neg]
  have z := pow_le_pow_left₀ (sub_nonneg.mpr m) ((sub_le_self _ n).trans dx) 2
  linarith only [z,a,pos]

def active (s : Scale) (O : Finset V) := fun i => if i ∈ O then F.load s i else 0
variable {F} {s : Scale} {O : Finset V} {B : V → Finset V}
namespace Route
variable (p : F.Route s O B)
def sumP := F.mix F.Y p.t p.π
def charge := M.ρ^2*rect (fun x y => p.t x*(p.t y*p.price.cost x y)) F.Y F.Y
lemma positive : F.valid p.sumP := fun i _ x _ => sum_nonneg fun y _ =>
  mul_nonneg (p.tn y) (p.pn y i x)
lemma limit : F.smaller p.sumP (F.uniform (F.active s O)) := p.col
lemma frac {c : ℝ} (hc : 1 ≤ c) :
    c*p.charge ≤ M.interaction F.Y F.C F.L (fun i => c*F.active s O i) := by
  let v := F.uniform (F.active s O)
  have h : (∑ y ∈ F.Y, p.t y * F.hit p.sumP y) ≤ ∑ y ∈ F.Y, F.hit v y :=
    sum_le_sum fun y _ => (mul_le_of_le_one_left (F.hit_pos p.positive y) (p.th y)).trans
      (F.hit_le p.limit y)
  have l : F.link p.sumP p.sumP ≤ F.link v v := F.link_le p.positive p.positive p.limit p.limit
  have ll := (F.link_pos p.positive p.positive).trans l
  have a : F.uniform (fun i => c*F.active s O i) = fun i x => c*v i x := rfl
  have m := zero_le_one.trans hc
  unfold charge
  rw [p.price_eq,F.energy,a,F.link_mul,F.swap v,F.link_mul,mul_left_comm c (M.ρ^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simp only [F.hit_mul,← mul_sum]
  change c*(2*(∑ y ∈ F.Y, p.t y * F.hit p.sumP y) + F.link p.sumP p.sumP) ≤ _
  linarith only [mul_le_mul_of_nonneg_left h m,mul_le_mul_of_nonneg_left l m,
    mul_le_mul_of_nonneg_left hc (mul_nonneg m ll)]

lemma baseEq (h : s.D = 0) : p.charge = M.ρ^2*rect p.price.cost F.Y F.Y := by
  have one (y) (hy : y ∈ F.Y) : p.t y = 1 := by
    have b := mul_le_mul_of_nonneg_left (single_le_sum (f:=fun x => 1 - p.t x)
      (fun x _ => sub_nonneg.mpr (p.th x)) hy) M.pos.le
    exact le_antisymm (p.th y) (sub_nonpos.mp (nonpos_of_mul_nonpos_right
      (b.trans (p.loss.trans_eq h)) M.pos))
  unfold charge
  congr 1
  exact sum_congr rfl fun y hy => sum_congr rfl fun x hx => by simp only [one x hx,one y hy,one_mul]
end Route
end CaseA.Model.Frame
