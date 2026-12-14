import C35b.Lattice
noncomputable section
namespace C35b.Selection
open Finset Filter
open scoped Topology

variable {g a b W : Seq} {c u : ℝ} {l r i j : ℕ} {S T : Sel}

theorem continuous_pay (c : ℝ) (hg : Positive g) (ha : Nonnegative a)
    (hl : l < r) (hv : Valid l r S) :
    ContinuousAt (fun b => pay c g b l r S) a := by
  have he : Continuous (fun b => edges g b l r S) := by
    unfold edges seg
    fun_prop
  have hn : Continuous (fun b : Seq => ∏ j ∈ S, b j / c) := by fun_prop
  exact hn.continuousAt.div he.continuousAt (edge_pos hg ha hl hv).ne'

def peak (c : ℝ) (g a : Seq) (l r : ℕ) :=
  (Ioo l r).powerset.sup' (powerset_nonempty _) (pay c g a l r)

theorem le_peak (c : ℝ) (g a : Seq) (hs : Valid l r S) : pay c g a l r S ≤ peak c g a l r :=
  le_sup' (pay c g a l r) (mem_powerset.mpr hs)

theorem peak_exists (c : ℝ) (g a : Seq) (l r : ℕ) :
    ∃ S, Valid l r S ∧ peak c g a l r = pay c g a l r S := by
  obtain ⟨S,hS,he⟩ := Finset.exists_mem_eq_sup' (powerset_nonempty (Ioo l r)) (pay c g a l r)
  exact ⟨S,mem_powerset.mp hS,he⟩

theorem peak_pos (c : ℝ) (hg : Positive g) (ha : Nonnegative a) (hl : l < r) :
    0 < peak c g a l r := by
  apply lt_of_lt_of_le _ (le_peak c g a (empty_subset (Ioo l r)))
  simpa using inv_pos.mpr (seg_pos hg ha hl)

theorem minimizer (c : ℝ) (hg : Positive g) (hl : l < r) (hw : Nonnegative W) :
    ∃ a ∈ Set.Icc (0:Seq) W, IsMinOn (fun b => peak c g b l r) (Set.Icc 0 W) a := by
  refine isCompact_Icc.exists_isMinOn ⟨0,le_rfl,hw⟩ ?_
  apply ContinuousOn.finset_sup'_apply (s := (Ioo l r).powerset)
    (f := fun S b => pay c g b l r S) (powerset_nonempty _)
  exact fun _ hs _ hb => (continuous_pay c hg hb.1 hl (mem_powerset.mp hs)).continuousWithinAt

structure Opt (c : ℝ) (g a W : Seq) (l r : ℕ) : Prop where
  hc : 0 < c
  hg : Positive g
  hl : l < r
  ha : Nonnegative a
  bound : a ≤ W
  free : ∀ i ∈ Ioo l r, a i < W i
  minimal : IsMinOn (fun b => peak c g b l r) (Set.Icc 0 W) a

def Tight (c : ℝ) (g a : Seq) (l r : ℕ) (S : Sel) :=
  Valid l r S ∧ pay c g a l r S = peak c g a l r

theorem Opt.variation (h : Opt c g a W l r) (b : ℝ → Seq)
    (cont : Continuous b) (h0 : b 0 = a)
    (box : ∀ᶠ t in 𝓝[>] (0:ℝ), b t ∈ Set.Icc 0 W)
    (dec : ∀ S, Tight c g a l r S →
      ∀ᶠ t in 𝓝[>] (0:ℝ), pay c g (b t) l r S < peak c g a l r) : False := by
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ S ∈ (Ioo l r).powerset,
      pay c g (b t) l r S < peak c g a l r := by
    refine (eventually_all_finset _).mpr ?_
    intro S hS
    have hv := mem_powerset.mp hS
    rcases (le_peak c g a hv).eq_or_lt with he|he
    · exact dec S ⟨hv,he⟩
    · have ha : Tendsto b (𝓝[>] (0:ℝ)) (𝓝 a) :=
        h0 ▸ cont.continuousAt.continuousWithinAt
      exact ((continuous_pay c h.hg h.ha h.hl hv).tendsto.comp ha).eventually_lt_const he
  obtain ⟨t,ht,hd⟩ := (box.and hh).exists
  exact (not_lt.mpr (h.minimal ht)) ((sup'_lt_iff _).mpr hd)

theorem Opt.common (h : Opt c g a W l r) (hs : Tight c g a l r S) (ht : Tight c g a l r T)
    (ns : S.Nonempty) (nt : T.Nonempty) :
    (S ∩ T).Nonempty ∧ Tight c g a l r (S ∩ T) := by
  have hp := peak_pos c h.hg h.ha h.hl
  have hm := lattice h.hc h.hg h.ha h.hl ht.1 (ht.2.symm ▸ hp) hs.1 (hs.2.symm ▸ hp)
  have hi : Valid l r (S ∩ T) := inter_subset_left.trans hs.1
  have hu : Valid l r (S ∪ T) := union_subset hs.1 ht.1
  have t1 := le_peak c g a hi
  have t2 := le_peak c g a hu
  have hu0 := pay_nonneg h.hc h.hg h.ha h.hl hu
  rw [hs.2,ht.2] at hm
  have hb := mul_le_mul_of_nonneg_left t2 (pay_nonneg h.hc h.hg h.ha h.hl hi)
  have he := le_antisymm t1 (le_of_mul_le_mul_right (hm.1.trans hb) hp)
  refine ⟨?_,hi,he⟩
  by_contra! he'
  exact (not_lt.mpr (hb.trans_eq (by rw [he]))) (hm.2 ns nt (disjoint_iff_inter_eq_empty.mpr he'))

theorem Opt.core (h : Opt c g a W l r)
    (hex : ∃ S, S.Nonempty ∧ Tight c g a l r S) :
    ∃ S, S.Nonempty ∧ Tight c g a l r S ∧
      ∀ T, T.Nonempty → Tight c g a l r T → S ⊆ T := by
  classical
  let C := (Ioo l r).powerset.filter (fun S => S.Nonempty ∧ Tight c g a l r S)
  have hm {U : Sel} (hu : U.Nonempty) (ht : Tight c g a l r U) : U ∈ C :=
    mem_filter.mpr ⟨mem_powerset.mpr ht.1,hu,ht⟩
  obtain ⟨U,hu,ht⟩ := hex
  obtain ⟨S,hs,hmin⟩ := C.exists_min_image Finset.card ⟨U,hm hu ht⟩
  obtain ⟨_,hn,ht'⟩ := mem_filter.mp hs
  refine ⟨S,hn,ht',?_⟩
  intro T hT htT
  obtain ⟨hi,hi'⟩ := h.common ht' htT hn hT
  exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (hmin _ (hm hi hi')))

end C35b.Selection
