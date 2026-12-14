module
public import New617.Arrival
public import Cutoff298.Block
@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA.Model.Frame
set_option maxHeartbeats 1600000
variable {V : Type*} [Fintype V] {M : Model V} {r : ℕ} {u : Setup} (F : M.Frame u r)

def mark (S : Finset V) (i : V) : ℝ := if i ∈ S then 1 else 0
def specialCost (S : Finset V) (w : V → ℝ) := M.ρ^2*((∑ y ∈ F.Y, F.hit (F.uniform (mark S)) y) +
  F.link (F.uniform (mark S)) (F.uniform w))
def duo (S : Finset V) := M.ρ^2*F.link (F.uniform (mark S)) (F.uniform (mark S))/2
def specialLaw (S R : Finset V) (f : ℝ) := fun i x =>
  if i ∈ S ∧ x ∈ M.safe (F.C i) R then M.ρ/f else 0
variable {S R O : Finset V} {w : V → ℝ} {f : ℝ}

lemma markNN (S : Finset V) : F.valid (F.uniform (mark S)) := by
  intro i _ x _; unfold uniform mark;split <;> norm_num
lemma lawNN (S R : Finset V) (pos : 0 < f) : F.valid (F.specialLaw S R f) := by
  intro i _ x _; unfold specialLaw;split
  · exact div_nonneg M.pos.le pos.le
  exact le_rfl
lemma lawSmall (S R : Finset V) (pos : 0 < f) : F.smaller (F.specialLaw S R f)
    (fun i x => M.ρ/f * F.uniform (mark S) i x) := by
  intro i _ x _
  by_cases a : i ∈ S
  · simp [specialLaw,uniform,mark,a];split
    · exact le_rfl
    exact div_nonneg M.pos.le pos.le
  simp [specialLaw,uniform,mark,a]
lemma lawFull {i} (hi : i ∈ S) (pos : 0 < f) (h : f ≤ M.mass (M.safe (F.C i) R)) :
    1 ≤ ∑ x ∈ F.C i, F.specialLaw S R f i x := by
  simp only [specialLaw,hi,true_and,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr (M.safe_sub _ _),sum_const,nsmul_eq_mul,← mul_div_assoc]
  rw [one_le_div pos,mul_comm];exact h
lemma lawSafe (S R : Finset V) (f : ℝ) (i) (_ : i ∈ F.L) (x) (_ : x ∈ F.C i)
    (y) (hy : y ∈ R) (t : touch M.G x y) : F.specialLaw S R f i x = 0 :=
  ite_eq_right fun a => (M.safe_mem.mp a.2).2 y hy (M.touch_sym t)

lemma lawCost (S R : Finset V) (pos : 0 < f) :
    F.link (F.specialLaw S R f) (F.specialLaw S R f)/2 ≤ F.duo S/f^2 := by
  have b := F.link_le (F.lawNN S R pos) (F.lawNN S R pos) (F.lawSmall S R pos) (F.lawSmall S R pos)
  rw [F.link_mul,F.swap (F.uniform (mark S)),F.link_mul] at b
  refine (div_le_div_of_nonneg_right b (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold duo; ring

omit [Fintype V] in
lemma sumMark {L : Finset V} (sub : S ⊆ L) (f : V → ℝ) :
    (∑ i ∈ L, mark S i * f i) = ∑ i ∈ S, f i := by
  simp [mark,ite_mul,inter_eq_right.mpr sub]
lemma markSum (sub : S ⊆ F.L) : (∑ i ∈ F.L, mark S i) = S.card := by
  simpa using sumMark sub (fun _ => 1)
lemma markCross (sub : S ⊆ F.L) (t : V → ℝ) :
    M.ρ^2*F.link (F.uniform (mark S)) (F.uniform t) =
      ∑ i ∈ S, ∑ j ∈ F.L, t j*M.offCross F.C i j := by
  rw [F.link_const,rect]
  simp only [mul_assoc,← mul_sum]
  exact sumMark sub _
lemma duoBound (sub : S ⊆ F.L) {n : ℕ} (sz : S.card ≤ n) (nn : 1 ≤ n) :
    F.duo S ≤ n*((n:ℝ)-1)*u.g/2 := by
  unfold duo
  rw [F.markCross sub]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have small (i) (hi : i ∈ S) :
      (∑ j ∈ F.L, mark S j*M.offCross F.C i j) ≤ ((n:ℝ)-1)*u.g := by
    rw [sumMark sub,← add_sum_erase _ _ hi,show M.offCross F.C i i=0 by simp [offCross],zero_add]
    have up := sum_le_sum (s:=S.erase i) fun j hj =>
      F.light.pair i (sub hi) j (sub (mem_of_mem_erase hj)) (Ne.symm (mem_erase.mp hj).1)
    simp only [offCross]
    rw [← sum_congr (rfl : S.erase i = S.erase i) (g:=fun j => if i=j then 0 else M.cross (F.C i) (F.C j))
      (f:=fun j => M.cross (F.C i) (F.C j)) (fun j hj => (ite_eq_right (Ne.symm (mem_erase.mp hj).1)).symm)]
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),
      Nat.cast_one] at up
    exact up.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right (Nat.cast_le.mpr sz) _) u.gp.le)
  have h := sum_le_sum small
  rw [sum_const,nsmul_eq_mul] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sz)
    (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast nn)) u.gp.le))

lemma addCost (S : Finset V) (w : V → ℝ) :
    M.interaction F.Y F.C F.L w + 2*F.specialCost S w + 2*F.duo S =
      M.interaction F.Y F.C F.L (fun i => mark S i + w i) := by
  rw [F.energy,F.energy]
  have e : F.uniform (fun i => mark S i + w i) =
      fun i x => F.uniform (mark S) i x + F.uniform w i x := rfl
  rw [e,F.link_add,F.link_add',F.link_add',F.swap (F.uniform w) (F.uniform (mark S))]
  simp only [F.hit_add,sum_add_distrib,specialCost,duo];ring

variable {F} (s : F.State)
include s
lemma State.gi {i} (hi : i ∈ F.L) : M.cross (F.C i) F.Y ≤ u.G := by
  let a := mark ({i} : Finset V)
  have h : ({i} : Finset V) ⊆ F.L := singleton_subset_iff.mpr hi
  have z : ∀ j ∈ F.L, a j ∈ Set.Icc (0:ℝ) 1 := by
    intro j _; unfold a mark;split <;> simp
  have sum : (∑ j ∈ F.L, a j) = 1 := by simp only [a,F.markSum h,card_singleton,Nat.cast_one]
  have e := F.errorBound z (Q:=1) (T:=u.K+2) (b:=2*u.G-u.β)
    sum.le (by linarith only [sum,F.high]) (by linarith only [u.g0])
    (by linarith only [u.g1]) s.dx
  unfold interaction at e
  rw [sumMark h,sum_singleton,← F.link_const a a] at e
  have b := mul_nonneg (sq_nonneg M.ρ) (F.link_pos (F.markNN {i}) (F.markNN {i}))
  unfold a at e
  linarith only [e,b,s.top]
lemma State.specialBound (sub : S ⊆ F.L) (card : S.card ≤ 1)
    (wn : ∀ i ∈ F.L, 0 ≤ w i) (sum : (∑ i ∈ F.L, w i) ≤ u.single.Q u.x) :
    F.specialCost S w ≤ u.W := by
  unfold specialCost
  rw [mul_add,F.hit_const,sumMark sub,F.markCross sub,← sum_add_distrib]
  have b (i) (hi : i ∈ S) : M.cross (F.C i) F.Y +
      (∑ j ∈ F.L, w j * M.offCross F.C i j) ≤ u.W := by
    have eq := sum_le_sum (s:=F.L) fun j hj =>
      mul_le_mul_of_nonneg_left (show M.offCross F.C i j ≤ u.g from by
        unfold offCross;split
        · exact u.gp.le
        exact F.light.pair i (sub hi) j hj ‹_›) (wn j hj)
    rw [← sum_mul] at eq
    linarith only [eq,s.gi (sub hi),u.gs1,mul_le_mul_of_nonneg_right sum u.gp.le]
  have h := sum_le_sum b
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans (mul_le_of_le_one_left u.Wp (by exact_mod_cast card))
end CaseA.Model.Frame
