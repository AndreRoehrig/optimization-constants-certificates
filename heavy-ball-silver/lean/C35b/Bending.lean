import C35b.Transfer

noncomputable section
namespace C35b.Bend
open Selection Finset
variable {S : List Step} {e : ℝ} {j r : ℕ} {T : Sel}

theorem prev_active (h : ∀ i ∈ T, 2/e < eta S i) (r : ℕ) :
    prev 0 T r = 0 ∨ 2/e < eta S (prev 0 T r) := by
  rcases T.eq_empty_or_nonempty with rfl|ht
  · simp
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup T ht (fun k => if k < r then k else 0)
  rw [prev,he]
  split <;> simp [h i hi]

theorem gain_last (c : ℝ) (g a : Seq) (ht : ∀ x ∈ T, x < j) :
    gain c g a 0 (insert j T) = gain c g a 0 T * (a j / c) / seg g a (prev 0 T j) j := by
  have hj : j ∉ T := fun hh => lt_irrefl j (ht j hh)
  have h : ∀ i ∈ T, seg g a (prev 0 (insert j T) i) i = seg g a (prev 0 T i) i :=
    fun i hi => by simp [prev_insert,not_lt.mpr (ht i hi).le]
  unfold gain
  rw [prod_insert hj,prod_insert hj,prod_congr rfl h]
  simp only [prev_insert,lt_self_iff_false,ite_false,max_eq_left (Nat.zero_le _)]
  ring

theorem keep_ready (he : Small e) (hv : Valid 0 (S.length+1) T)
    (h : ∀ i ∈ T, 2/e < eta S i) :
    Ready S e (prev 0 T (S.length+1))
      (gain (loss e) (prices (overhead e) S) (rewards e S) 0 T) := by
  induction T using Finset.induction_on_max with
  | empty => simpa [gain] using begin_chain he S
  | insert j T ht ih =>
    obtain ⟨hj,hs⟩ := bounds hv (mem_insert_self j T)
    have ha : ∀ i ∈ T, 2/e < eta S i := fun i hi => h i (mem_insert_of_mem hi)
    have hp : prev 0 T (S.length+1) = prev 0 T j :=
      le_antisymm (prev_le.mpr ⟨Nat.zero_le _,fun k hk _ => mem_le_prev _ hk (ht k hk)⟩)
        (prev_le.mpr ⟨Nat.zero_le _,fun k hk he' => mem_le_prev _ hk (he'.trans hs)⟩)
    have hr := ih (fun _ hi => hv (mem_insert_of_mem hi)) ha
    rw [hp] at hr
    rw [prev_insert,hp,ite_eq_left hs,max_eq_right (prev_lt hj T).le,gain_last _ _ _ ht]
    exact hr.next he (prev_active ha j) (prev_lt hj T) (by omega) (h j (mem_insert_self ..))

theorem bending : Bending := by
  intro e he
  refine ⟨overhead e,overhead_ge he,?_⟩
  intro S T hv
  have hg : Positive (prices (overhead e) S) := fun i =>
    zero_lt_one.trans_le (prices_one ((charge_le he).trans (overhead_ge he)) S i)
  have ha := rewards_nn e S
  by_cases h : ∀ i ∈ T, 2/e < eta S i
  · have hn : 0 ≤ gain (loss e) (prices (overhead e) S) (rewards e S) 0 T :=
      div_nonneg (prod_nonneg fun i _ => div_nonneg (ha i) (loss_pos he).le)
        (prod_nonneg fun i hi => (seg_pos hg ha (prev_lt (bounds hv hi).1 T)).le)
    exact (keep_ready he hv h).close he (prev_active h _)
      (Nat.le_of_lt_succ (prev_lt (Nat.succ_pos _) T)) hn
  · push Not at h
    obtain ⟨i,hi,hn⟩ := h
    have hz : rewards e S i / loss e = 0 := by simp [rewards,not_lt.mpr hn]
    rw [gain,prod_eq_zero hi hz,zero_div,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_nonneg (worst_nonneg S) (last_pos hg ha (Nat.succ_pos _) T).le

theorem exact_of_local (h : LocalEstimate) :
    exponent = Real.log (1+Real.sqrt 2) / Real.log 2 :=
  exact_of_bending_and_local bending h

end C35b.Bend
