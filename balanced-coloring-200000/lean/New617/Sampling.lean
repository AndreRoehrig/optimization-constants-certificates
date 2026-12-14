module
public import New617.Fee
@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA.Model
set_option maxHeartbeats 1600000
variable {V : Type*} [Fintype V] {M : Model V} {r : ℕ} {u : Setup} (F : M.Frame u r)

omit [Fintype V] in
theorem sample {ι : Type*} (N : Model V) (J : Finset ι) (A : ι → Finset V)
    (sep : (J:Set ι).PairwiseDisjoint A) (t g : V → ℝ)
    (tn : ∀ x, 0 ≤ t x) (gn : ∀ x, 0 ≤ g x)
    {D E : ℝ} (dp : 0 < D) (ep : 0 < E)
    (one : ∀ i ∈ J, D ≤ N.ρ*∑ x ∈ A i, t x)
    (two : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      D+E ≤ N.ρ*(∑ x ∈ A i, t x)+N.ρ*(∑ x ∈ A j, t x)) :
    ∃ Z ⊆ J.biUnion A, Z.card = J.card ∧
      N.bill g Z ≤ (N.ρ*(∑ x ∈ J.biUnion A, t x*g x))/D +
        (N.ρ^2*links N.cost J A (fun _ => t) (fun _ => t))/(D*E)/2 := by
  let m := fun i => N.ρ * ∑ x ∈ A i, t x
  let q := fun i x => N.ρ*t x/m i
  have pos (i) (hi : i ∈ J) : 0 < m i := dp.trans_le (one i hi)
  have wn (i) (hi : i ∈ J) (x) (_ : x ∈ A i) : 0 ≤ q i x :=
    div_nonneg (mul_nonneg N.pos.le (tn x)) (pos i hi).le
  have full (i) (hi : i ∈ J) : 1 ≤ ∑ x ∈ A i, q i x := by
    simp only [q,← sum_div,← mul_sum]
    exact (div_self (pos i hi).ne').symm.le
  obtain ⟨Z,hz,card,bill⟩ := N.pick J A q g gn wn full sep
  refine ⟨Z,hz,card,bill.trans (add_le_add ?_ (div_le_div_of_nonneg_right ?_ (by norm_num)))⟩
  · rw [le_div_iff₀' dp,sum_biUnion sep,mul_sum,mul_sum]
    refine sum_le_sum fun i hi => (mul_le_mul_of_nonneg_right (one i hi)
      (avg_pos (wn i hi) (fun x _ => gn x))).trans_eq ?_
    change m i * avg (A i) (q i) g = _
    unfold avg q
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have := pos i hi
    field_simp
  rw [le_div_iff₀' (mul_pos dp ep)]
  unfold links rect
  simp only [mul_sum]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  unfold offPair;split
  · simp
  rename_i n
  have low : D*E ≤ m i*m j := by
    have b : D+E ≤ m i+m j := two i hi j hj n
    have x : D ≤ m i := one i hi
    have y : D ≤ m j := one j hj
    linarith only [mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr y),
      mul_le_mul_of_nonneg_left b dp.le]
  simp only [pair,avg,mul_sum]
  refine sum_le_sum fun x hx => sum_le_sum fun y hy =>
    (mul_le_mul_of_nonneg_right low (mul_nonneg (wn i hi x hx)
      (mul_nonneg (wn j hj y hy) (N.nn x y)))).trans_eq ?_
  unfold q
  have a := pos i hi
  have b := pos j hj
  field_simp

namespace Frame
variable {F} {s : Scale} {O : Finset V} {B : V → Finset V}
namespace Route
variable (p : F.Route s O B)
def left (A : Finset V) := M.ρ*∑ x ∈ A, p.t x
def trim (A : Finset V) := A.filter fun x => 0 < p.t x
lemma leftTrim (A) : p.left (p.trim A) = p.left A := by
  unfold left trim
  rw [sum_filter]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  split
  · rfl
  exact le_antisymm (p.tn x) (le_of_not_gt ‹_›)
lemma leftBound {A : Finset V} (a : A ⊆ F.Y) : M.mass A - s.D ≤ p.left A := by
  have h := (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (f:=fun x => 1-p.t x)
    a (fun x _ _ => sub_nonneg.mpr (p.th x))) M.pos.le).trans p.loss
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  unfold left mass;linarith only [h]
lemma leftPair {A T : Finset V} (a : A ⊆ F.Y) (b : T ⊆ F.Y) (dis : Disjoint A T) :
    M.mass A + M.mass T - s.D ≤ p.left A + p.left T := by
  have h := p.leftBound (union_subset a b)
  rw [M.mass_add dis,left,sum_union dis,mul_add] at h
  exact h

lemma totalPairs (st : F.State) {K : Finset (Finset V)} (ks : K ⊆ st.J)
    {A : Finset V → Finset V} (sub : ∀ i ∈ K, A i ⊆ st.H i) :
    M.ρ^2*links p.joint.cost K A (fun _ => p.t) (fun _ => p.t) ≤
      (∑ i ∈ st.J, M.cross (st.H i) (F.Y \ st.H i)) + p.charge := by
  let B := fun x y => p.t x*(p.t y*p.price.cost x y)
  have bn (x y) : 0 ≤ B x y := mul_nonneg (p.tn x) (mul_nonneg (p.tn y) (p.price.nn x y))
  have subY : K.biUnion A ⊆ F.Y := biUnion_subset.mpr fun i hi => (sub i hi).trans (st.subY (ks hi))
  have sep : (K:Set (Finset V)).PairwiseDisjoint A := fun i hi j hj n =>
    (st.rows.sep (ks hi) (ks hj) n).mono (sub i hi) (sub j hj)
  have per (i) (hi : i ∈ K) :
      (∑ j ∈ K, offPair p.joint.cost A (fun _ => p.t) (fun _ => p.t) i j) ≤
        rect M.cl (st.H i) (F.Y \ st.H i) + rect B (A i) F.Y := by
    let v := fun x y => (if y ∉ st.H i then M.cl x y else 0) + B x y
    have vn (x y) : 0 ≤ v x y := by
      unfold v;split
      · exact add_nonneg (cl0 ..) (bn x y)
      simpa using bn x y
    calc
      _ ≤ ∑ j ∈ K, rect v (A i) (A j) := by
        refine sum_le_sum fun j hj => ?_
        unfold offPair;split
        · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => vn ..
        rename_i n
        simp only [pair,avg,mul_sum]
        refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
        have no : y ∉ st.H i := fun m =>
          disjoint_left.mp (st.rows.sep (ks hi) (ks hj) n) m (sub j hj hy)
        have c : M.edges.cost x y ≤ M.cl x y := by
          change (if M.G.Adj x y then (1:ℝ) else 0) ≤ _
          split
          · simp [cl,show touch M.G x y from Or.inr ‹_›]
          exact cl0 ..
        have h := (mul_le_of_le_one_left (mul_nonneg (p.tn y) (M.edges.nn x y)) (p.th x)).trans
          ((mul_le_of_le_one_left (M.edges.nn x y) (p.th y)).trans c)
        change p.t x*(p.t y*(M.edges.cost x y+p.price.cost x y)) ≤ v x y
        simp only [v,ite_eq_left no,B,mul_add]
        exact add_le_add_left h _
      _ = rect v (A i) (K.biUnion A) := by
        unfold rect
        simp only [sum_biUnion sep]
        rw [sum_comm]
      _ ≤ rect v (A i) F.Y := sum_le_sum fun x _ =>
        sum_le_sum_of_subset_of_nonneg subY fun y _ _ => vn x y
      _ ≤ _ := by
        simp only [v,rect,sum_add_distrib,← sum_filter,← sdiff_eq_filter]
        exact add_le_add_left (sum_le_sum_of_subset_of_nonneg (sub i hi)
          fun _ _ _ => sum_nonneg fun _ _ => cl0 ..) _
  have c := sum_le_sum per
  rw [sum_add_distrib] at c
  have w : (∑ i ∈ K, rect B (A i) F.Y) ≤ rect B F.Y F.Y := by
    unfold rect
    rw [← sum_biUnion sep]
    exact sum_le_sum_of_subset_of_nonneg subY (fun _ _ _ => sum_nonneg fun _ _ => bn ..)
  unfold charge
  refine (mul_le_mul_of_nonneg_left c (sq_nonneg _)).trans ?_
  rw [mul_add,mul_sum]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg ks (fun _ _ _ => M.cross_nn ..))
    (mul_le_mul_of_nonneg_left w (sq_nonneg _))
end Route
end Frame
end CaseA.Model
