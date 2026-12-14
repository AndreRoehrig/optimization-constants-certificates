import C35b.Vary
noncomputable section
namespace C35b.Selection
open Finset Filter
open scoped Topology
variable {g a W : Seq} {c : ℝ} {l r i j : ℕ} {S : Sel}

theorem Opt.two (h : Opt c g a W l r) (hs : Tight c g a l r S)
    (hsub : ∀ T, T.Nonempty → Tight c g a l r T → S ⊆ T)
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) (hji : a j ≤ a i) : False := by
  have hm := (hs.2.symm ▸ peak_pos c h.hg h.ha h.hl : 0 < pay c g a l r S)
  have hjp := weight_pos h.ha hm hj
  have hip := hjp.trans_le hji
  have hiw := sub_pos.mpr (h.free i (hs.1 hi))
  let δ (t : ℝ) := -t + t^2/(2*a i)
  let b (t : ℝ) := bump (bump a i t) j (δ t)
  have hb : Continuous b :=
    bump_cont j (bump_cont i continuous_const continuous_id) (by unfold δ; fun_prop)
  have he : b 0 = a := by simp [b,δ]
  have hi' (t) : b t i = a i + t := by simp [b,bump,hne]
  have hj' (t) : b t j = a j + δ t := by simp [b,bump,hne.symm]
  have hrest (t k) (hk : k ≠ i) (hk' : k ≠ j) : b t k = a k := by simp [b,bump,hk,hk']
  have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < a j ∧ t < W i - a i := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hjp hiw)] with t ht using ⟨ht.1,lt_min_iff.mp ht.2⟩
  apply h.variation b hb he
  · filter_upwards [hsmall] with t ht
    obtain ⟨ht,htj,htw⟩ := ht
    have ht' := htj.trans_le hji
    have hd : δ t ≤ 0 := by
      unfold δ
      have : t^2/(2*a i) ≤ t := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    constructor
    · intro k
      change 0 ≤ b t k
      by_cases h1 : k = i
      · subst k; rw [hi']; positivity
      by_cases h2 : k = j
      · subst k; rw [hj']; unfold δ
        linarith [show 0 ≤ t^2/(2*a i) by positivity]
      rw [hrest _ _ h1 h2]
      exact h.ha k
    · intro k
      by_cases h1 : k = i
      · subst k; rw [hi']; linarith
      by_cases h2 : k = j
      · subst k; rw [hj']; linarith [h.bound j]
      rw [hrest _ _ h1 h2]
      exact h.bound k
  · intro T ht
    filter_upwards [hsmall] with t he'
    obtain ⟨ht0,htj,_⟩ := he'
    rw [← ht.2]
    rcases T.eq_empty_or_nonempty with he|hn
    · subst T
      unfold b
      rw [pay_empty,pay_empty,seg_bump _ _ (hs.1 hj),seg_bump _ _ (hs.1 hi)]
      rw [← one_div, ← one_div]
      apply one_div_lt_one_div_of_lt (seg_pos h.hg h.ha h.hl)
      unfold δ
      linarith [show 0 < t^2/(2*a i) by positivity]
    · have hT := hsub T hn ht
      have hp : 0 < pay c g a l r T := ht.2.symm ▸ peak_pos c h.hg h.ha h.hl
      refine pay_decreases h.hc h.hg h.ha h.hl ht.1 hp (hT hi) (hT hj) hne (hrest t) ?_
      rw [hi',hj']
      exact bump_decreases hji hip ht0 (htj.trans_le hji)

theorem Opt.pivot (h : Opt c g a W l r) (hn : (Ioo l r).Nonempty) :
    ∃ i ∈ Ioo l r, Tight c g a l r {i} := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨S,ns,hs,hsub⟩ := h.core (h.some hi)
  have h1 : S.card ≤ 1 := by
    rw [card_le_one]
    intro p hp q hq
    by_contra ne
    rcases le_total (a p) (a q) with e|e
    · exact h.two hs hsub hq hp (Ne.symm ne) e
    · exact h.two hs hsub hp hq ne e
  obtain ⟨j,rfl⟩ := card_eq_one.mp (le_antisymm h1 (card_pos.mpr ns))
  exact ⟨j,hs.1 (mem_singleton_self _),hs⟩

end C35b.Selection
