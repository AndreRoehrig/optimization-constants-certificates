module
public import New617.Loads
public import New617.Choice
@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA.Model.Frame
set_option maxHeartbeats 1600000
variable {V : Type*} [Fintype V] {M : Model V} {r : ℕ} {u : Setup} (F : M.Frame u r)

structure Route (s : Scale) (O : Finset V) (B : V → Finset V) where
  t : V → ℝ
  π : V → V → V → ℝ
  tn : ∀ y, 0 ≤ t y
  th : ∀ y, t y ≤ 1
  loss : M.ρ*(∑ y ∈ F.Y, (1-t y)) ≤ s.D
  pn : ∀ y i x, 0 ≤ π y i x
  src : ∀ y i x, π y i x ≠ 0 →
    i ∈ O ∧ y ∈ F.W i ∧ ¬touch M.G x y ∧ x ∉ B i
  full : ∀ y ∈ F.Y, 0 < t y → ∀ i ∈ O, touch M.G i y → 1 ≤ ∑ x ∈ F.C i, π y i x
  col : ∀ i ∈ F.L, ∀ x ∈ F.C i, (∑ y ∈ F.Y, t y*π y i x) ≤
    if i ∈ O then F.load s i else 0

variable {s : Scale} {O : Finset V} {B : V → Finset V} {j l : ℝ}
lemma uniqueW {i h y : V} (hi : i ∈ F.L) (hh : h ∈ F.L)
    (a : y ∈ F.W i) (b : y ∈ F.W h) : i=h := by
  by_contra n
  exact disjoint_left.mp (F.ws hi hh n) a b

theorem route (fit : Fits s u.a u.m u.w u.V u.p u.A u.N j l)
    (sub : O ⊆ F.L) (bound : ∀ i ∈ F.L, M.mass (B i) ≤ s.v) :
    Nonempty (F.Route s O B) := by
  choose! w wn wz wr wc wd using fun i hi => F.serve fit i hi (B i) (bound i hi)
  let h := fun y i => if y ∈ F.W i then 1-∑ x ∈ F.C i, w i y x else 0
  let t := fun y => 1-∑ i ∈ O, h y i
  let p := fun y i x => if i ∈ O ∧ y ∈ F.W i then w i y x / t y else 0
  have eq (y i) (hi : i ∈ O) (a : y ∈ F.W i) : t y = ∑ x ∈ F.C i, w i y x := by
    unfold t
    rw [sum_eq_single_of_mem i hi (fun z hz ne => ite_eq_right fun hy =>
      ne (F.uniqueW (sub hz) (sub hi) hy a))]
    simp [a]
  have tn (y) : 0 ≤ t y := by
    by_cases ex : ∃ i ∈ O, y ∈ F.W i
    · obtain ⟨i,hi,hy⟩ := ex
      rw [eq y i hi hy]
      exact sum_nonneg fun x _ => wn i (sub hi) y x
    unfold t
    rw [sum_eq_zero (fun i hi => ite_eq_right fun hy => ex ⟨i,hi,hy⟩)]
    norm_num
  have hn (y i) (hi : i ∈ O) : 0 ≤ h y i := by
    unfold h; split
    · exact sub_nonneg.mpr (wr i (sub hi) y ‹_›)
    exact le_rfl
  refine ⟨⟨t,p,tn,fun y => sub_le_self _ (sum_nonneg (hn y)),?_,?_,?_,?_,?_⟩⟩
  · simp only [t,sub_sub_cancel]
    rw [sum_comm,mul_sum]
    calc
      _ ≤ ∑ i ∈ O, F.a i * (s.D/u.A) := by
        refine sum_le_sum fun i hi => le_trans ?_ (wd i (sub hi))
        apply mul_le_mul_of_nonneg_left _ M.pos.le
        unfold h
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun y hy => (mem_filter.mp hy).2)
          (fun y hy _ => sub_nonneg.mpr (wr i (sub hi) y hy))
      _ ≤ s.D := by
        rw [← sum_mul]
        have ub : (∑ i ∈ O, F.a i) ≤ u.A := le_trans
          (sum_le_sum_of_subset_of_nonneg sub (fun _ hi _ => F.a0 hi)) F.deficit
        exact (mul_le_mul_of_nonneg_right ub (div_nonneg fit.dp u.AP.le)).trans_eq
          (mul_div_cancel₀ _ u.AP.ne')
  · intro y i x
    unfold p; split
    · exact div_nonneg (wn i (sub ‹_ ∧ _›.1) y x) (tn y)
    exact le_rfl
  · intro y i x hx
    unfold p at hx
    split at hx
    · rename_i a
      have mem : x ∈ M.options F.P i y \ B i := by
        by_contra bad
        exact hx (by rw [wz i (sub a.1) y a.2 x bad,zero_div])
      exact ⟨a.1,a.2,(mem_filter.mp (mem_sdiff.mp mem).1).2,(mem_sdiff.mp mem).2⟩
    contradiction
  · intro y hy pos i hi m
    have a := F.req i (sub hi) y hy m
    simp only [p,ite_eq_left (And.intro hi a),← sum_div,← eq y i hi a,div_self pos.ne',le_refl]
  · intro i hi x hx
    by_cases a : i ∈ O
    · rw [ite_eq_left a]
      refine le_trans ?_ (wc i hi x hx)
      calc
        _ ≤ ∑ y ∈ F.Y, if y ∈ F.W i then w i y x else 0 := by
          refine sum_le_sum fun y _ => ?_
          by_cases b : y ∈ F.W i
          · simp only [p,ite_eq_left (And.intro a b),ite_eq_left b]
            rcases (tn y).eq_or_lt with z|z
            · rw [← z,zero_mul];exact wn i hi y x
            rw [mul_div_cancel₀ _ z.ne']
          simp [p,b]
        _ ≤ _ := by
          rw [← sum_filter]
          exact sum_le_sum_of_subset_of_nonneg (fun y hy => (mem_filter.mp hy).2)
            (fun y _ _ => wn i hi y x)
    simp [p,a]
end CaseA.Model.Frame
