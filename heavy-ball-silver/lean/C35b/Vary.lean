import C35b.Minimize
noncomputable section
namespace C35b.Selection
open Finset Filter
open scoped Topology

variable {g a b W : Seq} {c u : ℝ} {l r i j : ℕ} {S : Sel}

theorem edge_congr (g : Seq) (l r : ℕ) (h : ∀ k ∉ S, a k = b k) :
    edges g a l r S = edges g b l r S := by
  refine prod_congr rfl ?_
  intro t _
  unfold seg
  congr 1
  refine sum_congr rfl ?_
  intro k hk
  exact h k fun hh => not_le.mpr (mem_Ioo.mp hk).1 (mem_le_prev _ hh (mem_Ioo.mp hk).2)

def bump (a : Seq) (i : ℕ) (t : ℝ) : Seq := fun k => a k + if k = i then t else 0

theorem bump_cont (i : ℕ) {F : Type*} [TopologicalSpace F] {d : F → Seq} {f : F → ℝ}
    (hd : Continuous d) (hf : Continuous f) :
    Continuous (fun t => bump (d t) i (f t)) := by
  apply continuous_pi
  intro k
  by_cases he : k = i
  · simp only [bump,ite_eq_left he]; exact (continuous_apply k |>.comp hd).add hf
  · simp [bump,he]; exact (continuous_apply k |>.comp hd)

theorem seg_bump (g a : Seq) (hi : i ∈ Ioo l r) (t : ℝ) :
    seg g (bump a i t) l r = seg g a l r + t := by
  simp [seg,bump,sum_add_distrib,hi,add_assoc]

@[simp] theorem bump_zero (a : Seq) (i : ℕ) : bump a i 0 = a := by ext; simp [bump]

theorem Opt.some (h : Opt c g a W l r) (hi : i ∈ Ioo l r) :
    ∃ S, S.Nonempty ∧ Tight c g a l r S := by
  by_contra bad
  have hb : 0 < W i - a i := sub_pos.mpr (h.free i hi)
  apply h.variation (bump a i) (bump_cont i continuous_const continuous_id) (bump_zero a i)
  · filter_upwards [Ioo_mem_nhdsGT hb] with t ht
    constructor
    · intro k; change 0 ≤ bump a i t k
      exact add_nonneg (h.ha k) (by split <;> linarith [ht.1])
    · intro k; unfold bump
      split
      · subst k; linarith [ht.2]
      · simpa using h.bound k
  · intro S hs
    have he := not_nonempty_iff_eq_empty.mp (fun hn => bad ⟨S,hn,hs⟩)
    subst S
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [← hs.2,pay_empty,pay_empty,seg_bump g a hi]
    simpa only [one_div] using one_div_lt_one_div_of_lt
      (seg_pos h.hg h.ha h.hl) (lt_add_of_pos_right _ ht')

theorem bump_decreases (hji : a j ≤ a i)
    (hi : 0 < a i) {t : ℝ} (ht : 0 < t) (ht' : t < a i) :
    (a i + t)*(a j + (-t + t^2/(2*a i))) < a i * a j := by
  field_simp
  have h1 := mul_lt_mul_of_pos_right ht' (sq_pos_of_pos ht)
  have h2 := mul_le_mul_of_nonneg_right hji (mul_nonneg hi.le ht.le)
  nlinarith

theorem pay_decreases (hc : 0 < c) (hg : Positive g) (ha : Nonnegative a)
    (hl : l < r) (hv : Valid l r S) (hp : 0 < pay c g a l r S)
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) (h : ∀ k, k ≠ i → k ≠ j → b k = a k)
    (hlt : b i * b j < a i * a j) :
    pay c g b l r S < pay c g a l r S := by
  have hj' : j ∈ S.erase i := mem_erase.mpr ⟨hne.symm,hj⟩
  have he : edges g b l r S = edges g a l r S :=
    edge_congr g l r fun k hk => h k (by rintro rfl; contradiction) (by rintro rfl; contradiction)
  have hq : (∏ k ∈ (S.erase i).erase j,b k / c) = ∏ k ∈ (S.erase i).erase j,a k / c :=
    prod_congr rfl fun k hk => by
      rw [h k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]
  have hp' : 0 < ∏ k ∈ (S.erase i).erase j,a k / c :=
    prod_pos fun k hk => div_pos (weight_pos ha hp (mem_of_mem_erase (mem_of_mem_erase hk))) hc
  unfold pay
  rw [he]
  apply div_lt_div_of_pos_right _ (edge_pos hg ha hl hv)
  rw [← mul_prod_erase _ _ hi,← mul_prod_erase _ _ hj', hq,
      ← mul_prod_erase _ (fun k => a k / c) hi,← mul_prod_erase _ (fun k => a k / c) hj',
      ← mul_assoc,← mul_assoc,div_mul_div_comm,div_mul_div_comm]
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hlt (mul_pos hc hc)) hp'

end C35b.Selection
