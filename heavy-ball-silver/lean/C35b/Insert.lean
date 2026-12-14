import C35b.Segments
noncomputable section
namespace C35b.Selection
open Finset
variable {g a : Seq} {c : ℝ} {l r i j k : ℕ} {S T : Sel}

def candidates (r j : ℕ) (S : Sel) := {i ∈ insert r S | j < i}
def nxt (r j : ℕ) (S : Sel) (hr : j < r) : ℕ :=
  (candidates r j S).min' ⟨r, by simp [candidates,hr]⟩

theorem nxt_spec (S : Sel) (hr : j < r) :
    nxt r j S hr ∈ insert r S ∧ j < nxt r j S hr :=
  mem_filter.mp (Finset.min'_mem _ _)

theorem nxt_le (hr : j < r) (hi : i ∈ insert r S) (hj : j < i) :
    nxt r j S hr ≤ i :=
  min'_le _ _ (mem_filter.mpr ⟨hi,hj⟩)

theorem nxt_mono (hr : j < r) (h : S ⊆ T) : nxt r j T hr ≤ nxt r j S hr :=
  nxt_le hr (insert_subset_insert r h (nxt_spec S hr).1) (nxt_spec S hr).2

theorem prev_nxt (l : ℕ) (hr : j < r) (hj : j ∉ S) :
    prev l S (nxt r j S hr) = prev l S j := by
  refine le_antisymm (prev_le.mpr ⟨le_prev .., ?_⟩) (prev_le.mpr ⟨le_prev .., ?_⟩)
  · intro k hk he
    have hne : k ≠ j := by rintro rfl; contradiction
    have hnk : ¬ j < k := fun hn => not_le.mpr he (nxt_le hr (mem_insert_of_mem hk) hn)
    exact mem_le_prev l hk (by omega)
  · exact fun _ hk h => mem_le_prev l hk (h.trans (nxt_spec S hr).2)

theorem edges_insert (g a : Seq) (hl : l < j) (hr : j < r) (HS : Valid l r S) (hj : j ∉ S) :
    edges g a l r (insert j S) * seg g a (prev l S j) (nxt r j S hr) =
    edges g a l r S * seg g a (prev l S j) j * seg g a j (nxt r j S hr) := by
  let n := nxt r j S hr
  have hn : n ∈ insert r S ∧ j < n := nxt_spec S hr
  have hp : prev l S n = prev l S j := prev_nxt l hr hj
  have hpn : prev l (insert j S) n = j := by
    rw [prev_insert, ite_eq_left hn.2, hp, max_eq_right (prev_lt hl S).le]
  have hpj : prev l (insert j S) j = prev l S j := by simp [prev_insert]
  have he (i : ℕ) (hi : i ∈ (insert r S).erase n) :
      prev l (insert j S) i = prev l S i := by
    obtain ⟨hne,hm⟩ := mem_erase.mp hi
    rw [prev_insert]
    by_cases h : j < i
    · have hni : n < i := lt_of_le_of_ne (nxt_le hr hm h) (Ne.symm hne)
      have hh : n ∈ S := by
        rcases mem_insert.mp hn.1 with heq | heq
        · have hi' := (mem_insert.mp hm).resolve_left (by omega)
          exact False.elim (by have := bounds HS hi'; omega)
        · exact heq
      rw [ite_eq_left h,max_eq_left (hn.2.le.trans (mem_le_prev _ hh hni))]
    · simp [h]
  have heq : (∏ i ∈ (insert r S).erase n, seg g a (prev l (insert j S) i) i) =
      ∏ i ∈ (insert r S).erase n, seg g a (prev l S i) i := by
    exact prod_congr rfl fun i hi => by rw [he i hi]
  unfold edges
  rw [insert_comm, prod_insert (show j ∉ insert r S by simp [hj,hr.ne]),
      ← prod_erase_mul _ (fun i => seg g a (prev l (insert j S) i) i) hn.1,
      ← prod_erase_mul _ (fun i => seg g a (prev l S i) i) hn.1, hpj,hpn,hp,heq]
  dsimp [n]
  ring

def ratio (c w x y : ℝ) : ℝ := w / c * ((x+w+y)/(x*y))

theorem ratio_nonneg (hc : 0 < c) {x w y : ℝ} (hw : 0 ≤ w) (hx : 0 < x) (hy : 0 < y) :
    0 ≤ ratio c w x y := by unfold ratio; positivity

theorem ratio_strict (hc : 0 < c) {x w y u v : ℝ} (hw : 0 < w)
    (hu : 0 < u) (hv : 0 < v) (hx : u ≤ x) (hy : v ≤ y) (hlt : u < x ∨ v < y) :
    ratio c w x y < ratio c w u v := by
  unfold ratio
  apply mul_lt_mul_of_pos_left _ (div_pos hw hc)
  have hp := hu.trans_le hx
  have hq := hv.trans_le hy
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hxy : u*v < x*y := hlt.elim (fun h => mul_lt_mul_of_lt_of_le_of_pos_of_nonneg h hy hv
    (hu.le.trans hx)) (fun h => mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hx h hv.le (hu.trans_le hx))
  linarith [mul_lt_mul_of_pos_left hxy hw, mul_le_mul_of_nonneg_left hx
    (show 0 ≤ y*v by positivity),mul_le_mul_of_nonneg_left hy (show 0 ≤ x*u by positivity)]

theorem pay_insert (hg : Positive g) (ha : Nonnegative a) (hl : l < j) (hr : j < r)
    (hs : Valid l r S) (hj : j ∉ S) (c : ℝ) :
    pay c g a l r (insert j S) = pay c g a l r S *
      ratio c (a j) (seg g a (prev l S j) j) (seg g a j (nxt r j S hr)) := by
  have hi : Valid l r (insert j S) := insert_subset (mem_Ioo.mpr ⟨hl,hr⟩) hs
  have hx := seg_pos hg ha (prev_lt hl S)
  have hy := seg_pos hg ha (nxt_spec S hr).2
  have hd := edge_pos hg ha (hl.trans hr) hs
  have hd' := edge_pos hg ha (hl.trans hr) hi
  have he := edges_insert g a hl hr hs hj
  rw [seg_split g a (prev_lt hl S) (nxt_spec S hr).2] at he
  unfold pay ratio
  rw [prod_insert hj, ← mul_div_assoc (a j / c), div_mul_div_comm,
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination -(a j / c * (∏ i ∈ S, a i/c)) * he

end C35b.Selection
