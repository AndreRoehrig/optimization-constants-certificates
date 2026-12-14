module
public import Cutoff298.CaseABlocking

@[expose] public section
open Davis617 Finset Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA.Model

variable {V ι : Type*} (M : Model V) {r : ℕ}

/-- Integer tangents for the other colors. -/
structure Floors (r : ℕ) : Prop where
  base : M.Hereditary
  int : ∀ U : Finset V, ∀ k : ℕ, 1 ≤ k → k ≤ r → ∀ z : ℝ, M.mass U = k+z →
    (k:ℝ)-z^2-M.ρ*k*(k-1:ℝ) ≤ M.phi U ∧
    k-z^2-M.ρ*k*(k-1:ℝ)+2*z*(1-M.ρ*k) ≤ M.phi U

lemma floors [Fintype V] (color : {e : Sym2 V // ¬e.IsDiag} → Fin r)
    (j : Fin r) (hr : 2 ≤ r) (no : ¬Witness color)
    (hg : M.G = targetGraph color j) (rate : M.ρ * r = 1) : M.Floors r := by
  refine ⟨hereditary M color j hr no hg rate, ?_⟩
  intro U k lo hi z h
  have f := turan M color j hr no hg rate U k z h
  have e : M.phi U = 2*M.mass U - (M.mass U)^2 + M.W U := by unfold phi W; ring
  rw [e,h]
  have l : (1:ℝ) ≤ k := by exact_mod_cast lo
  have u : M.ρ*k ≤ 1 := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) M.pos.le).trans_eq rate
  refine ⟨?_, by linarith only [f.2]⟩
  rcases le_total z 0 with neg|pos
  · linarith only [f.1,mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg M.pos.le (sub_nonneg.mpr l)) neg]
  linarith only [f.2,mul_nonneg pos (sub_nonneg.mpr u)]

def offCross (C : ι → Finset V) (i j : ι) : ℝ :=
  if i = j then 0 else M.cross (C i) (C j)

def interaction (Y : Finset V) (C : ι → Finset V) (L : Finset ι) (q : ι → ℝ) :=
  2*(∑ i ∈ L, q i*M.cross (C i) Y) +
  rect (fun i j => q i*q j*M.offCross C i j) L L

lemma offCross_sym (C : ι → Finset V) (i j : ι) :
    M.offCross C i j = M.offCross C j i := by
  simp only [offCross, eq_comm (a:=i), M.cross_sym (C i) (C j)]

lemma offCross_nn (C : ι → Finset V) (i j : ι) :
    0 ≤ M.offCross C i j := by
  unfold offCross
  split
  · exact le_rfl
  exact M.cross_nn ..

lemma cross_join (A : Finset V) {S T : Finset V} (sep : Disjoint S T) :
    M.cross A (S ∪ T) = M.cross A S + M.cross A T := by
  simp only [cross,rect,sum_union sep,sum_add_distrib,mul_add]

lemma interaction_step (Y : Finset V) (C : ι → Finset V) (L : Finset ι)
    {i} (fresh : i ∉ L) (out : Disjoint Y (C i)) (q : ι → ℝ) :
    M.interaction Y C (insert i L) q =
      (1-q i)*M.interaction Y C L q +
      q i*(2*M.cross (C i) Y + M.interaction (Y ∪ C i) C L q) := by
  let R (a b : ι) := q a*q b*M.offCross C a b
  have sy (a b) : R a b = R b a := by dsimp [R];rw [mul_comm (q a), M.offCross_sym]
  have ze (a) : R a a = 0 := by simp [R,offCross]
  have plus : (∑ j ∈ L, R i j) = q i * ∑ j ∈ L, q j*M.cross (C j) (C i) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have ne : i ≠ j := fun k => fresh (k.symm ▸ hj)
    simp only [R,offCross,ne,↓reduceIte,M.cross_sym (C i),mul_assoc]
  unfold interaction
  rw [sum_insert fresh,rect_insert sy ze fresh,plus]
  simp only [M.cross_join _ out,mul_add,sum_add_distrib]
  unfold R
  ring

/-- Randomly inserting a clique of mass 1-a with probability t,
written as the convex combination of the two induction hypotheses. -/
private lemma mix (d a b n p k t : ℝ) (hp : 0 ≤ p) :
    (1-t)*(b-k+d^2+p*(n^2-k)) +
    t*(b+1-a^2-(k+1)+(d-a)^2+p*((n+1)^2-(k+1))) ≤
    b-k+(d-t*a)^2+p*((n+t)^2-k) := by
  linarith only [sq_nonneg (t*a), mul_nonneg hp (sq_nonneg t)]

theorem weighted (base : M.Floors r) (Y : Finset V) (k : ℕ) (d : ℝ)
    (ord : M.mass Y = k+d) (C : ι → Finset V) (L : Finset ι) (q : ι → ℝ)
    (lo : 1 ≤ k) (hi : k + L.card ≤ r)
    (clq : ∀ i ∈ L, M.G.IsClique (C i : Set V))
    (out : ∀ i ∈ L, Disjoint (C i) Y)
    (sep : (L:Set ι).PairwiseDisjoint C)
    (qt : ∀ i ∈ L, q i ∈ Set.Icc (0:ℝ) 1) :
    M.interaction Y C L q ≤ M.phi Y-k +
      (d - ∑ i ∈ L, q i*(1-M.mass (C i)))^2 +
      M.ρ*(((k:ℝ)+∑ i ∈ L, q i)^2-k) := by
  induction L using Finset.induction_on generalizing Y k d with
  | empty =>
    have u := (base.int Y k lo (by simpa using hi) d ord).1
    simp only [interaction,rect,sum_empty]
    linarith only [u]
  | @insert i L h ih =>
    have ii : i ∈ insert i L := mem_insert_self ..
    have st : L ⊆ insert i L := subset_insert ..
    have di := (out i ii).symm
    rw [card_insert_of_notMem h] at hi
    have fq (j) (hj : j ∈ L) := clq _ (st hj)
    have ft (j) (hj : j ∈ L) := qt _ (st hj)
    have sp : (L:Set ι).PairwiseDisjoint C :=
      fun _ a _ b => sep (st a) (st b)
    let a := 1-M.mass (C i)
    have ord' : M.mass (Y ∪ C i) = ((k+1:ℕ):ℝ)+(d-a) := by
      rw [M.mass_add di,ord,Nat.cast_add,Nat.cast_one]
      dsimp [a];ring
    have out' (j) (hj : j ∈ L) : Disjoint (C j) (Y ∪ C i) :=
      disjoint_union_right.mpr ⟨out _ (st hj), sep (st hj) ii (fun h' => h (h' ▸ hj))⟩
    have out0 (j) (hj : j ∈ L) := out j (st hj)
    have z := ih Y k d ord lo (by omega) fq out0 sp ft
    have u := ih (Y ∪ C i) (k+1) (d-a) ord' (by omega) (by omega) fq out' sp ft
    have eq : M.phi (C i) = 1-a^2 := by
      have w := M.clique_W (clq _ ii)
      unfold phi a
      unfold W at w
      linarith only [w]
    rw [M.union_phi di,eq,Nat.cast_add,Nat.cast_one] at u
    have m := mix (d-∑ j ∈ L, q j*(1-M.mass (C j))) a (M.phi Y)
      (k+∑ j ∈ L, q j) M.ρ k (q i) M.pos.le
    rw [M.interaction_step Y C L h di,sum_insert h,sum_insert h]
    have zz := mul_le_mul_of_nonneg_left z (sub_nonneg.mpr (qt i ii).2)
    have uu := mul_le_mul_of_nonneg_left u (qt i ii).1
    dsimp only [a] at m uu
    linarith only [m,zz,uu]
end CaseA.Model
