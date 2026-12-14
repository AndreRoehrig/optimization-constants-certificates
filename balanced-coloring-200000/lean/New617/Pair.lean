module
public import New617.Single
@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA.Model.Frame.State
set_option maxHeartbeats 1600000
variable {V : Type*} [Fintype V] {M : Model V} {r : ℕ} {u : Setup} {F : M.Frame u r} (s : F.State)

lemma otherRows (a) (ha : a ∈ s.U) :
    ∃ I ⊆ F.L, ∃ K ⊆ s.J, K.card + I.card + 1 = r ∧
      (∀ i ∈ I, Disjoint (F.B i) (s.row a)) ∧ (∀ j ∈ K, Disjoint (s.H j) (s.row a)) ∧
      (∀ x ∈ s.row a, ∀ i ∈ I, ∀ j ∈ I, touch M.G i x → touch M.G j x → i=j) := by
  have t := s.count
  cases a with
  | inl b =>
    have hb := inl_mem_disjSum.mp ha
    refine ⟨F.L.erase b,erase_subset ..,s.J,Subset.rfl,?_,?_,?_,?_⟩
    · have := card_pos.mpr ⟨b,hb⟩
      rw [card_erase_of_mem hb];omega
    · exact fun i hi => F.sep (mem_of_mem_erase hi) hb (mem_erase.mp hi).1
    · exact fun j hj => ((F.out b hb).mono_right (s.subY hj)).symm
    intro x hx i hi j hj g h
    by_contra n
    have a : ({i,j,b}:Finset V) ⊆ support M.G F.P x :=
      insert_subset (mem_filter.mpr ⟨F.light.sub (mem_of_mem_erase hi),g⟩)
        (insert_subset (mem_filter.mpr ⟨F.light.sub (mem_of_mem_erase hj),h⟩)
          (singleton_subset_iff.mpr (F.supp b hb x hx)))
    have m := (card_le_card a).trans (F.light.piv.ceil x)
    simp [n,(mem_erase.mp hi).1,(mem_erase.mp hj).1] at m
  | inr b =>
    have hb := inr_mem_disjSum.mp ha
    refine ⟨F.L,Subset.rfl,s.J.erase b,erase_subset ..,?_,?_,?_,?_⟩
    · have := card_pos.mpr ⟨b,hb⟩
      rw [card_erase_of_mem hb];omega
    · exact fun i hi => (F.out i hi).mono_right (s.subY hb)
    · exact fun j hj => s.rows.sep (mem_of_mem_erase hj) hb (mem_erase.mp hj).1
    intro x hx i hi j hj g h
    exact F.uniqueW hi hj (F.req i hi x (s.subY hb hx) g) (F.req j hj x (s.subY hb hx) h)

lemma pairCredit (a) (ha : a ∈ s.U) (x) (hx : x ∈ s.row a) (y) (hy : y ∈ s.row a)
    (no : ¬touch M.G x y) (px : s.total x < M.miss (s.row a) x)
    (py : s.total y < M.miss (s.row a) y) : u.σ ≤ s.total x+s.total y := by
  by_contra! small
  have ne : x ≠ y := fun h => no (.inl h)
  obtain ⟨I,il,K,kj,count,light,heavy,unique⟩ := s.otherRows a ha
  let R : Finset V := {x,y}
  have sz : R.card = 2 := by simp [R,ne]
  have sub : R ⊆ s.row a := insert_subset hx (singleton_subset_iff.mpr hy)
  have ind : M.G.IsIndepSet (R:Set V) := by
    intro p hp q hq n t
    simp only [R,mem_coe,mem_insert,mem_singleton] at hp hq
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
    · exact n rfl
    · exact no (.inr t)
    · exact no (.inr t.symm)
    exact n rfl
  have total : ∑ p ∈ R, s.total p ≤ u.σ := by simpa [R,ne] using small.le
  have theta : u.θ ≤ u.σ := by linarith only [u.θs,u.θl,show 0 < eps by norm_num [eps]]
  have short (p) (h : p ∈ R) : s.total p < u.σ := by
    have b := (mem_insert.mp h)
    rcases b with t|t
    · rw [t];exact px.trans (s.single a ha x hx px)
    rw [mem_singleton.mp t];exact py.trans (s.single a ha y hy py)
  have cap (i) (hi : i ∈ K) :
      M.mass (s.H i) - 2*(u.σ+u.γ) ≤ M.mass (M.safe (s.H i) R) := by
    refine le_trans (sub_le_sub_left ?_ _) (M.safe_size ..)
    have t (p) (hp : p ∈ R) : M.deg (s.H i) p ≤ u.σ+u.γ := by
      by_contra! h
      have out : p ∉ s.H i := fun e => disjoint_left.mp (heavy i hi) e (sub hp)
      have c := s.credit_le (inr_mem_disjSum.mpr (kj hi)) p
      rw [s.heavy_credit out h.le] at c
      linarith only [h,c,short p hp]
    simpa only [sum_const,nsmul_eq_mul,sz,Nat.cast_ofNat] using sum_le_sum t
  have contacts (i) (hi : i ∈ I) :
      M.deg (F.C i) x + M.deg (F.C i) y ≤ u.σ+u.ξ+u.lam := by
    have earned (p) (hp : p ∈ s.row a) (h : u.lam ≤ M.deg (F.C i) p) :
        M.deg (F.C i) p ≤ s.total p+u.ξ := by
      have out : p ∉ F.B i := fun m => disjoint_left.mp (light i hi) m hp
      have c := s.credit_le (inl_mem_disjSum.mpr (il hi)) p
      rw [s.light_credit out h] at c
      linarith only [c]
    rcases le_total u.lam (M.deg (F.C i) x) with e|e <;>
      rcases le_total u.lam (M.deg (F.C i) y) with g|g
    · linarith only [earned x hx e,earned y hy g,small,theta,u.θp,u.θl,show 0 < eps by norm_num [eps]]
    · linarith only [earned x hx e,g,small,s.total_nn y]
    · linarith only [earned y hy g,e,small,s.total_nn x]
    linarith only [e,g,u.θs]
  refine Need.twoPoint (s:=s) (I:=I) (R:=R) (K:=K) ?_
  refine ⟨il,kj,sz,by omega,ind,fun i hi => (light i hi).mono (F.inc i (il hi)) sub,
    fun p hp => unique p (sub hp),?_,?_,?_,theta,total⟩
  · intro i hi _ _ _
    refine le_trans ?_ (M.safe_size ..)
    have h : 1-M.mass (F.C i) ≤ u.a := F.a1 (il hi)
    simp only [R,sum_insert (show x ∉ ({y}:Finset V) by simp [ne]),sum_singleton]
    linarith only [contacts i hi,h]
  · intro i hi
    linarith only [s.low (kj hi),cap i hi]
  intro i hi j hj n
  linarith only [s.twice (kj hi) (kj hj) n,cap i hi,cap j hj]

include s in
theorem impossible : False := s.close s.single s.pairCredit
end CaseA.Model.Frame.State
