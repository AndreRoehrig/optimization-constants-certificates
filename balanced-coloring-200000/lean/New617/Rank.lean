module
public import New617.Config
@[expose] public section
open Finset Davis617
open scoped Classical
noncomputable section
namespace CaseA
variable {V : Type*}

structure Seed (c : Setup) (P T : Finset V) (d : V → ℝ) : Prop where
  inc : T ⊆ P
  size : T.card = c.N
  light : ∀ i ∈ P \ T, d i ≤ c.a
  budget : ∑ i ∈ P \ T, d i ≤ c.A

def Spent (P : Finset V) (d : V → ℝ) (n : ℕ) (b : ℝ) :=
  ∃ S ⊆ P, S.card = n ∧ ∑ i ∈ P \ S, d i < b

lemma next_rank {P : Finset V} {d : V → ℝ} (sz : 200000 ≤ P.card)
    (nn : ∀ i ∈ P, 0 ≤ d i) (no : ∀ c T, Seed c P T d → False)
    (c : Setup) {n : ℕ} {b : ℝ} (old : Spent P d n b)
    (inc : n ≤ c.N) (budget : b ≤ c.A) :
    Spent P d (c.N+1) (b - ((c.N:ℝ)+1-n)*c.a) := by
  obtain ⟨S,sp,sc,sd⟩ := old
  have hs : c.N-n ≤ (P \ S).card := by
    rw [card_sdiff_of_subset sp,sc]
    have := c.ncap; omega
  obtain ⟨U,us,uc,top⟩ := Erdos617.WidthIntegral.exists_heaviest (P \ S) d (c.N-n) hs
  have up := us.trans sdiff_subset
  have sep : Disjoint S U := disjoint_left.mpr fun _ x y => (mem_sdiff.mp (us y)).2 x
  have count : (S ∪ U).card = c.N := by rw [card_union_of_disjoint sep,uc,sc];omega
  have ex : ∃ i ∈ P \ (S ∪ U), c.a < d i := by
    by_contra! h
    refine no c (S ∪ U) ⟨union_subset sp up,count,h,?_⟩
    have sub : P \ (S ∪ U) ⊆ P \ S := sdiff_subset_sdiff Subset.rfl subset_union_left
    exact (sum_le_sum_of_subset_of_nonneg sub (fun i t _ => nn _ (mem_sdiff.mp t).1)).trans
      (sd.le.trans budget)
  obtain ⟨i,hi,hi'⟩ := ex
  have im := mem_sdiff.mp hi
  have hu : i ∈ (P \ S) \ U := by simpa [sdiff_sdiff_left] using hi
  have all (j) (hj : j ∈ insert i U) : c.a ≤ d j := by
    rcases mem_insert.mp hj with rfl|h
    · exact hi'.le
    exact hi'.le.trans (top i hu j h)
  have q := sum_le_sum all
  rw [sum_const,card_insert_of_notMem (mem_sdiff.mp hu).2,nsmul_eq_mul,uc,
    Nat.cast_add,Nat.cast_one,Nat.cast_sub inc] at q
  refine ⟨insert i (S ∪ U),insert_subset im.1 (union_subset sp up),
    by rw [card_insert_of_notMem im.2,count],?_⟩
  have t := sum_sdiff (insert_subset (mem_sdiff.mp hu).1 us) (f:=d)
  rw [sdiff_sdiff_left,show S ∪ insert i U = insert i (S ∪ U) by ext; simp] at t
  linarith only [t,q,sd]

namespace Model
variable (M : Model V)

/-- Mark more indices only when they have enough incoming doubles. -/
theorem grow (P D : Finset V) (s : V → Finset V) (T : Finset V)
    (c : Setup) (tp : T ⊆ P) (tn : T.card = c.N) :
    ∃ H ⊆ P, T ⊆ H ∧ c.m*((H.card:ℝ)-c.N) ≤ M.mass (inside D s H) ∧
      ∀ i ∈ P \ H, M.mass (incoming D s H i) ≤ c.m := by
  let pool := P.powerset.filter fun H => T ⊆ H
  let score (H : Finset V) := M.mass (inside D s H)-c.m*H.card
  have mem : T ∈ pool := mem_filter.mpr ⟨mem_powerset.mpr tp,Subset.rfl⟩
  obtain ⟨H,hH,best⟩ := pool.exists_max_image score ⟨T,mem⟩
  obtain ⟨hp,th⟩ := mem_filter.mp hH
  have hp' := mem_powerset.mp hp
  refine ⟨H,hp',th,?_,?_⟩
  · have h := best T mem
    simp only [score,tn] at h
    linarith only [h,M.mass_nn (inside D s T)]
  intro i hi
  obtain ⟨ip,ih⟩ := mem_sdiff.mp hi
  have b := best (insert i H) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset ip hp'),th.trans (subset_insert ..)⟩)
  dsimp only [score] at b
  rw [card_insert_of_notMem ih,Nat.cast_add,Nat.cast_one] at b
  have dis : Disjoint (inside D s H) (incoming D s H i) :=
    disjoint_left.mpr fun _ hx hy => ih ((mem_filter.mp hx).2 (mem_filter.mp hy).2.1)
  have sub : inside D s H ∪ incoming D s H i ⊆ inside D s (insert i H) := by
    intro y hy
    rcases mem_union.mp hy with t|t
    · exact mem_filter.mpr ⟨(mem_filter.mp t).1,(mem_filter.mp t).2.trans (subset_insert ..)⟩
    exact mem_filter.mpr ⟨(mem_filter.mp t).1,(mem_filter.mp t).2.2⟩
  have q := M.mass_mono sub
  rw [M.mass_add dis] at q
  linarith only [q,b]
end Model
end CaseA
