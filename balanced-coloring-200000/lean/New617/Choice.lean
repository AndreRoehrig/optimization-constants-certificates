module
public import Cutoff298.CaseABlocking
@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA

variable {V ι β : Type*}

def avg (A : Finset V) (w f : V → ℝ) := ∑ x ∈ A, w x * f x
lemma avg_add (A : Finset V) (w f g : V → ℝ) :
    avg A w (fun x => f x + g x) = avg A w f + avg A w g := by
  simp only [avg,mul_add,sum_add_distrib]
lemma avg_sum (A : Finset V) (w : V → ℝ) (B : Finset ι) (f : ι → V → ℝ) :
    avg A w (fun x => ∑ i ∈ B, f i x) = ∑ i ∈ B, avg A w (f i) := by
  simp only [avg,mul_sum]; rw [sum_comm]
lemma avg_pos {A : Finset V} {w f : V → ℝ}
    (h : ∀ x ∈ A, 0 ≤ w x) (k : ∀ x ∈ A, 0 ≤ f x) : 0 ≤ avg A w f :=
  sum_nonneg fun x hx => mul_nonneg (h x hx) (k x hx)
lemma avg_pick (A : Finset V) (w f : V → ℝ) (wn : ∀ x ∈ A, 0 ≤ w x)
    (wt : 1 ≤ ∑ x ∈ A, w x) (fn : ∀ x, 0 ≤ f x) :
    ∃ x ∈ A, f x ≤ avg A w f := by
  obtain ⟨x,hx,lo⟩ := A.exists_min_image f (nonempty_iff_ne_empty.mpr (by
    intro hn; norm_num [hn] at wt))
  refine ⟨x,hx,?_⟩
  have ub := mul_le_mul_of_nonneg_right wt (fn x)
  rw [one_mul,sum_mul] at ub
  exact ub.trans (sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (lo y hy) (wn y hy))

def pair (K : V → V → ℝ) (A B : Finset V) (w v : V → ℝ) :=
  avg A w fun x => avg B v (K x)
lemma pair_sym {K : V → V → ℝ} (s : ∀ x y, K x y = K y x)
    (A B : Finset V) (w v : V → ℝ) : pair K A B w v = pair K B A v w := by
  simp only [pair,avg,mul_sum]
  rw [sum_comm (s:=A) (t:=B)]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [s x y,mul_left_comm]

def offPair (K : V → V → ℝ) (C : ι → Finset V) (w z : ι → V → ℝ) (i j : ι) :=
  if i = j then 0 else pair K (C i) (C j) (w i) (z j)
def links (K : V → V → ℝ) (I : Finset ι) (C : ι → Finset V) (w z : ι → V → ℝ) :=
  rect (offPair K C w z) I I
def hits (K : V → V → ℝ) (I : Finset ι) (C : ι → Finset V) (w : ι → V → ℝ) (y : V) :=
  ∑ i ∈ I, avg (C i) (w i) (fun x => K x y)

namespace Model
variable (M : Model V) {r : ℕ}

theorem pick (J : Finset ι) (A : ι → Finset V) (q : ι → V → ℝ) (f : V → ℝ)
    (nn : ∀ x, 0 ≤ f x) (wn : ∀ i ∈ J, ∀ x ∈ A i, 0 ≤ q i x)
    (mass : ∀ i ∈ J, 1 ≤ ∑ x ∈ A i, q i x)
    (sep : (J:Set ι).PairwiseDisjoint A) :
    ∃ Z ⊆ J.biUnion A, Z.card = J.card ∧
      M.bill f Z ≤ (∑ i ∈ J, avg (A i) (q i) f) + links M.cost J A q q/2 := by
  induction J using Finset.induction_on generalizing f with
  | empty => exact ⟨∅,by simp [bill,links,rect]⟩
  | @insert i J out ih =>
    have ii : i ∈ insert i J := mem_insert_self ..
    have st : J ⊆ insert i J := subset_insert ..
    let tax := fun x => f x + ∑ j ∈ J, avg (A j) (q j) (M.cost x)
    obtain ⟨x,hx,cheap⟩ := avg_pick (A i) (q i) tax (wn i ii) (mass i ii)
      (fun x => add_nonneg (nn _) (sum_nonneg fun j hj =>
        avg_pos (wn j (st hj)) (fun y _ => M.nn x y)))
    have mean : avg (A i) (q i) tax = avg (A i) (q i) f +
        ∑ j ∈ J, offPair M.cost A q q i j := by
      dsimp [tax]
      rw [avg_add,avg_sum (A i) (q i) J (fun j x => avg (A j) (q j) (M.cost x))]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      simp only [offPair,pair,show i ≠ j from fun h => out (h ▸ hj),↓reduceIte]
    rw [mean] at cheap
    obtain ⟨Z,s,sz,cost⟩ := ih (fun y => f y + M.cost x y)
      (fun y => add_nonneg (nn _) (M.nn _ _))
      (fun j h => wn j (st h)) (fun j h => mass j (st h)) (fun _ a _ b => sep (st a) (st b))
    have fresh : x ∉ Z := by
      intro a
      obtain ⟨j,hj,t⟩ := mem_biUnion.mp (s a)
      exact disjoint_left.mp (sep ii (st hj) (fun e => out (e ▸ hj))) hx t
    refine ⟨insert x Z,?_,?_,?_⟩
    · rw [biUnion_insert]
      exact insert_subset (mem_union_left _ hx) (s.trans subset_union_right)
    · rw [card_insert_of_notMem fresh,card_insert_of_notMem out,sz]
    have sy (a b) : offPair M.cost A q q a b = offPair M.cost A q q b a := by
      by_cases h : a = b
      · rw [h]
      simp only [offPair,h,Ne.symm h,↓reduceIte]
      exact pair_sym M.sym ..
    simp only [bill,links,sum_add_distrib,avg_add] at cost
    rw [bill,sum_insert fresh,rect_insert M.sym M.diag fresh,sum_insert out,
      links,rect_insert sy (fun i => by simp [offPair]) out]
    dsimp [tax] at cheap
    linarith only [cheap,cost]

theorem clash (cap : ∀ I : Finset V, M.G.IsIndepSet (I:Set V) → I.card ≤ r)
    (T : Finset V) (J : Finset ι) (A : ι → Finset V) (q : ι → V → ℝ)
    (sep : (J:Set ι).PairwiseDisjoint A) (out : ∀ i ∈ J, Disjoint (A i) T)
    (wn : ∀ i ∈ J, ∀ x ∈ A i, 0 ≤ q i x)
    (mass : ∀ i ∈ J, 1 ≤ ∑ x ∈ A i, q i x) :
    (T.card:ℝ)+J.card ≤ r + rect M.edges.cost T T/2 +
      (∑ y ∈ T, hits M.cl J A q y) + links M.cl J A q q/2 := by
  have nn (x y) : 0 ≤ M.cl x y := by unfold cl; split <;> norm_num
  let f := fun x => ∑ y ∈ T, M.cl x y
  obtain ⟨Z,sub,sz,h⟩ := M.edges.pick J A q f (fun _ => sum_nonneg fun _ _ => nn ..) wn mass sep
  have d : Disjoint Z T := ((disjoint_biUnion_left _ _ _).mpr out).mono_left sub
  have e := decomp M.edges.cost M.edges.sym (show Z ⊆ T ∪ Z from subset_union_right)
  rw [union_sdiff_cancel_right d.symm] at e
  have l := M.deletion cap (T ∪ Z)
  rw [card_union_of_disjoint d.symm,sz,Nat.cast_add,e.1] at l
  have ub (x y : V) : M.edges.cost x y ≤ M.cl x y := by
    by_cases a : M.G.Adj x y
    · simp [edges,cl,touch,a]
    simp only [edges,a,↓reduceIte]
    exact nn ..
  have e1 : rect M.edges.cost Z T ≤ ∑ z ∈ Z, f z :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => ub ..
  have e2 : links M.edges.cost J A q q ≤ links M.cl J A q q := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    unfold offPair
    split
    · exact le_rfl
    exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
      (sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (ub x y) (wn _ hj _ hy)) (wn _ hi _ hx)
  have eq : (∑ i ∈ J, avg (A i) (q i) f) = ∑ y ∈ T, hits M.cl J A q y := by
    simp only [f,hits,avg,mul_sum]
    rw [sum_comm (s:=T) (t:=J)]
    exact sum_congr rfl fun i _ => sum_comm
  rw [eq] at h
  unfold bill at h
  linarith only [l,e.2,h,e1,e2]
end Model
end CaseA
