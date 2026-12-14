import C35b.Insert
namespace C35b.Selection
open Finset
variable {g a : Seq} {c : ℝ} {l r i j k : ℕ} {S T : Sel}

theorem changed (_hl : l < j) (hr : j < r) (hs : Valid l r S)
    (hn : S.Nonempty) (hj : j ∉ S) : l < prev l S j ∨ nxt r j S hr < r := by
  obtain ⟨k, hk⟩ := hn
  have hne : j ≠ k := by rintro rfl; contradiction
  rcases lt_or_gt_of_ne hne with h|h
  · exact .inr ((nxt_le hr (mem_insert_of_mem hk) h).trans_lt (bounds hs hk).2)
  · exact .inl ((bounds hs hk).1.trans_le (mem_le_prev _ hk h))

theorem ins_mono (hc : 0 < c) (hg : Positive g) (ha : Nonnegative a)
    (hl : l < j) (hr : j < r) (hj : 0 < a j) (hu : S ⊆ T) :
    ratio c (a j) (seg g a (prev l S j) j) (seg g a j (nxt r j S hr)) ≤
    ratio c (a j) (seg g a (prev l T j) j) (seg g a j (nxt r j T hr)) ∧
    ((prev l S j < prev l T j ∨ nxt r j T hr < nxt r j S hr) →
    ratio c (a j) (seg g a (prev l S j) j) (seg g a j (nxt r j S hr)) <
    ratio c (a j) (seg g a (prev l T j) j) (seg g a j (nxt r j T hr))) := by
  have hp := prev_mono l j hu
  have hq := nxt_mono hr hu
  have he : prev l S j < prev l T j ∨ nxt r j T hr < nxt r j S hr →
      seg g a (prev l T j) j < seg g a (prev l S j) j ∨
      seg g a j (nxt r j T hr) < seg g a j (nxt r j S hr) :=
    Or.imp (fun h => seg_left hg ha h (prev_lt hl T)) (seg_right hg ha (nxt_spec T hr).2)
  have hx : seg g a (prev l T j) j ≤ seg g a (prev l S j) j :=
    hp.eq_or_lt.elim (fun e => by rw [e]) (fun h => (seg_left hg ha h (prev_lt hl T)).le)
  have hy : seg g a j (nxt r j T hr) ≤ seg g a j (nxt r j S hr) :=
    hq.eq_or_lt.elim (fun e => by rw [e]) (fun h => (seg_right hg ha (nxt_spec T hr).2 h).le)
  have hh := fun h => ratio_strict hc hj (seg_pos hg ha (prev_lt hl T))
    (seg_pos hg ha (nxt_spec T hr).2) hx hy (he h)
  refine ⟨?_, hh⟩
  by_cases h : prev l S j < prev l T j ∨ nxt r j T hr < nxt r j S hr
  · exact (hh h).le
  · push Not at h
    rw [le_antisymm hp h.1, le_antisymm h.2 hq]

theorem lattice (hc : 0 < c) (hg : Positive g) (ha : Nonnegative a)
    (hlr : l < r) (ht : Valid l r T) (hpt : 0 < pay c g a l r T)
    (hs : Valid l r S) (hps : 0 < pay c g a l r S) :
    pay c g a l r S * pay c g a l r T ≤ pay c g a l r (S ∩ T) * pay c g a l r (S ∪ T) ∧
    (S.Nonempty → T.Nonempty → Disjoint S T →
      pay c g a l r S * pay c g a l r T < pay c g a l r (S ∩ T) * pay c g a l r (S ∪ T)) := by
  let P := pay c g a l r
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hu : S ⊆ T
    · rw [inter_eq_left.mpr hu, union_eq_right.mpr hu]
      exact ⟨le_rfl, fun ⟨i,hi⟩ _ hd => False.elim (disjoint_left.mp hd hi (hu hi))⟩
    obtain ⟨j,hj,hnj⟩ := not_subset.mp hu
    obtain ⟨hl,hr⟩ := bounds hs hj
    let A := S.erase j
    have has : A ⊆ S := erase_subset _ _
    have hva : Valid l r A := has.trans hs
    have hva' := pay_full_pos hc hg ha hlr hva
      (fun _ hk => weight_pos ha hps (has hk))
    have ih' := ih A (erase_ssubset hj) hva hva'
    have hv : Valid l r (A ∪ T) := union_subset hva ht
    have hNA : j ∉ A := notMem_erase _ _
    have hNT : j ∉ A ∪ T := by simp [hNA,hnj]
    have hrw : S = insert j A := (insert_erase hj).symm
    have hi : S ∩ T = A ∩ T := by ext; simp [hrw,hnj]
    have hun : S ∪ T = insert j (A ∪ T) := by rw [hrw,insert_union]
    have hw := weight_pos ha hps hj
    have hcomp := ins_mono hc hg ha hl hr hw (show A ⊆ A ∪ T from subset_union_left)
    let R := fun X => ratio c (a j) (seg g a (prev l X j) j) (seg g a j (nxt r j X hr))
    have hr0 (X) : 0 < R X := by
      have hx := seg_pos hg ha (prev_lt hl X)
      have hy := seg_pos hg ha (nxt_spec X hr).2
      unfold R ratio
      positivity
    have hm : P A * P T * R A ≤ P (A ∩ T) * P (A ∪ T) * R (A ∪ T) :=
      mul_le_mul ih'.1 hcomp.1 (hr0 A).le
        (le_trans (mul_pos hva' hpt).le ih'.1)
    rw [hi,hun,hrw,pay_insert hg ha hl hr hva hNA,pay_insert hg ha hl hr hv hNT,
        mul_right_comm (pay _ _ _ _ _ A), ← mul_assoc (pay _ _ _ _ _ (A ∩ T))]
    refine ⟨hm,fun _ htne hd => ?_⟩
    by_cases h : A.Nonempty
    · exact (mul_lt_mul_of_pos_right (ih'.2 h htne
        (Disjoint.mono_left has (by rwa [← hrw] at hd))) (hr0 A)).trans_le
        (mul_le_mul_of_nonneg_left hcomp.1 ((mul_pos hva' hpt).le.trans ih'.1))
    · have hh := not_nonempty_iff_eq_empty.mp h
      have hnxt : nxt r j ∅ hr = r := by
        have hl' := (nxt_spec ∅ hr).1
        simpa using hl'
      have hr' : R A < R (A ∪ T) := by
        apply hcomp.2
        rw [hh, empty_union, prev_empty, hnxt]
        exact changed hl hr ht htne hnj
      exact (mul_lt_mul_of_pos_left hr' (mul_pos hva' hpt)).trans_le
        (mul_le_mul_of_nonneg_right ih'.1 (hr0 _).le)

end C35b.Selection
