import C35b.Limit

/- The reciprocal of a selection cost is continuous even when weights vanish. -/
noncomputable section
namespace C35b.Selection
open Finset
abbrev Seq := ℕ → ℝ
abbrev Sel := Finset ℕ
abbrev Valid (l r : ℕ) (S : Sel) := S ⊆ Ioo l r
abbrev Positive (g : Seq) := ∀ i, 0 < g i
abbrev Nonnegative (a : Seq) := ∀ i, 0 ≤ a i

def seg (g a : Seq) (l r : ℕ) : ℝ := ∑ i ∈ Ico l r, g i + ∑ i ∈ Ioo l r, a i
def prev (l : ℕ) (S : Sel) (i : ℕ) : ℕ := max l (S.sup fun j => if j < i then j else 0)
def edges (g a : Seq) (l r : ℕ) (S : Sel) : ℝ :=
  ∏ i ∈ insert r S, seg g a (prev l S i) i
def pay (c : ℝ) (g a : Seq) (l r : ℕ) (S : Sel) : ℝ :=
  (∏ j ∈ S, a j / c) / edges g a l r S

variable {g a : Seq} {c : ℝ} {l r i j k : ℕ} {S T : Sel}

theorem bounds (hs : Valid l r S) (hi : i ∈ S) : l < i ∧ i < r := mem_Ioo.mp (hs hi)

theorem seg_pos (hg : Positive g) (ha : Nonnegative a) (hl : l < r) :
    0 < seg g a l r := by
  exact add_pos_of_pos_of_nonneg (sum_pos (fun i _ => hg i) ⟨l, mem_Ico.mpr ⟨le_rfl,hl⟩⟩)
    (sum_nonneg fun i _ => ha i)

theorem seg_split (g a : Seq) (hl : l < j) (hr : j < r) :
    seg g a l r = seg g a l j + a j + seg g a j r := by
  have hs : Ioo l r = insert j (Ioo l j ∪ Ioo j r) := by
    ext p; simp; omega
  have hd : Disjoint (Ioo l j) (Ioo j r) := by
    rw [disjoint_left]; intro i; simp; omega
  unfold seg
  rw [hs, sum_insert (by simp), sum_union hd, ← sum_Ico_consecutive g hl.le hr.le]
  ring

theorem seg_left (hg : Positive g) (ha : Nonnegative a) (hi : i < j) (hj : j < k) :
    seg g a j k < seg g a i k := by
  rw [seg_split _ _ hi hj]
  linarith [seg_pos hg ha hi, ha j]

theorem seg_right (hg : Positive g) (ha : Nonnegative a) (hi : i < j) (hj : j < k) :
    seg g a i j < seg g a i k := by
  rw [seg_split _ _ hi hj]
  linarith [seg_pos hg ha hj, ha j]

theorem prev_le : prev l S i ≤ j ↔ l ≤ j ∧ ∀ k ∈ S, k < i → k ≤ j := by
  simp [prev, Finset.sup_le_iff]; grind

theorem le_prev (l i : ℕ) (S : Sel) : l ≤ prev l S i := (prev_le.mp le_rfl).1

theorem mem_le_prev (l : ℕ) (hk : k ∈ S) (h : k < i) : k ≤ prev l S i :=
  (prev_le.mp le_rfl).2 k hk h

theorem prev_lt (hl : l < i) (S : Sel) : prev l S i < i := by
  have h : prev l S i ≤ i-1 := prev_le.mpr ⟨by omega, fun k _ h => by omega⟩
  omega

theorem prev_mono (l i : ℕ) (h : S ⊆ T) : prev l S i ≤ prev l T i :=
  prev_le.mpr ⟨le_prev .., fun _ hk hi => mem_le_prev _ (h hk) hi⟩

@[simp] theorem prev_empty (l i : ℕ) : prev l ∅ i = l :=
  le_antisymm (prev_le.mpr ⟨le_rfl, by simp⟩) (le_prev ..)

theorem prev_insert (l : ℕ) (S : Sel) (j i : ℕ) :
    prev l (insert j S) i = max (prev l S i) (if j < i then j else 0) := by
  simp only [prev, sup_insert]
  exact (by rw [max_comm (if j < i then j else 0), max_assoc])

theorem edge_pos (hg : Positive g) (ha : Nonnegative a) (hl : l < r) (hs : Valid l r S) :
    0 < edges g a l r S := by
  apply prod_pos
  intro i hi
  apply seg_pos hg ha
  apply prev_lt
  rcases mem_insert.mp hi with rfl|hi
  · exact hl
  · exact (bounds hs hi).1

theorem pay_nonneg (hc : 0 < c) (hg : Positive g) (ha : Nonnegative a) (hl : l < r)
    (hs : Valid l r S) : 0 ≤ pay c g a l r S :=
  div_nonneg (prod_nonneg fun i _ => div_nonneg (ha i) hc.le) (edge_pos hg ha hl hs).le

theorem pay_full_pos (hc : 0 < c) (hg : Positive g) (ha : Nonnegative a) (hl : l < r)
    (hs : Valid l r S) (hp : ∀ j ∈ S, 0 < a j) : 0 < pay c g a l r S :=
  div_pos (prod_pos fun i hi => div_pos (hp i hi) hc) (edge_pos hg ha hl hs)

theorem weight_pos (ha : Nonnegative a) (h : 0 < pay c g a l r S) (hj : j ∈ S) : 0 < a j := by
  by_contra! h'
  have hz := le_antisymm h' (ha j)
  unfold pay at h
  rw [prod_eq_zero hj (by rw [hz,zero_div]), zero_div] at h
  exact lt_irrefl _ h

@[simp] theorem pay_empty (c : ℝ) (g a : Seq) (l r : ℕ) :
    pay c g a l r ∅ = (seg g a l r)⁻¹ := by simp [pay,edges]

theorem combined (hl : l < j) (hr : j < r) (hs : Valid l j S) (ht : Valid j r T) :
    Valid l r (insert j (S ∪ T)) := by
  intro i hi
  rw [mem_Ioo]
  rcases mem_insert.mp hi with h | h
  · subst i; exact ⟨hl,hr⟩
  · rcases mem_union.mp h with h|h
    · have := bounds hs h; omega
    · have := bounds ht h; omega

theorem pay_split (c : ℝ) (g a : Seq) (hl : l < j) (hr : j < r) (hs : Valid l j S)
    (ht : Valid j r T) :
    pay c g a l r (insert j (S ∪ T)) = (a j / c) * pay c g a l j S * pay c g a j r T := by
  have hj : j ∉ S ∪ T := by simp [show j ∉ S from fun h => lt_irrefl _ (bounds hs h).2,
    show j ∉ T from fun h => lt_irrefl _ (bounds ht h).1]
  have hd : Disjoint S T := by
    rw [disjoint_left]; intro k hk hkt; exact lt_asymm (bounds hs hk).2 (bounds ht hkt).1
  have hd' : Disjoint (insert j S) (insert r T) := by
    rw [disjoint_left]; intro k hk hkt
    have h1 : k ≤ j := (mem_insert.mp hk).elim le_of_eq (fun h => (bounds hs h).2.le)
    have h2 : j < k := (mem_insert.mp hkt).elim (fun h => h.symm ▸ hr) (fun h => (bounds ht h).1)
    omega
  let U := insert j (S ∪ T)
  have hprev (i : ℕ) (h : i ∈ insert j S) : prev l U i = prev l S i := by
    have hi : i ≤ j := (mem_insert.mp h).elim le_of_eq (fun h => (bounds hs h).2.le)
    refine le_antisymm (prev_le.mpr ⟨le_prev .., ?_⟩) (prev_mono l i (by intro a ha; simp [U,ha]))
    intro k hk hki
    simp only [U,mem_insert,mem_union] at hk
    rcases hk with rfl|hk|hk
    · omega
    · exact mem_le_prev _ hk hki
    · have := bounds ht hk; omega
  have hnxt (i : ℕ) (h : i ∈ insert r T) : prev l U i = prev j T i := by
    have hi : j < i := (mem_insert.mp h).elim (fun e => e.symm ▸ hr) (fun h => (bounds ht h).1)
    have hz := le_prev j i T
    apply le_antisymm
    · refine prev_le.mpr ⟨hl.le.trans hz, ?_⟩
      intro k hk hki
      simp only [U,mem_insert,mem_union] at hk
      rcases hk with rfl|hk|hk
      · exact hz
      · exact (bounds hs hk).2.le.trans hz
      · exact mem_le_prev _ hk hki
    · exact prev_le.mpr ⟨mem_le_prev _ (by simp [U]) hi,
        fun k hk hki => mem_le_prev _ (by simp [U,hk]) hki⟩
  have he : edges g a l r U = edges g a l j S * edges g a j r T := by
    have hset : insert r U = insert j S ∪ insert r T := by ext; simp [U]
    unfold edges
    rw [hset, prod_union hd']
    congr 1
    · exact prod_congr rfl (fun i hi => by rw [hprev i hi])
    · exact prod_congr rfl (fun i hi => by rw [hnxt i hi])
  unfold pay
  rw [prod_insert hj, prod_union hd, he]
  ring

end C35b.Selection
