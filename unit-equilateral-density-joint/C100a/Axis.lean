module

public import C100a.Interpolation

@[expose] public section

namespace C100a.Radial
open Jet
noncomputable section

theorem kernel_curvature (W : Wave) {c : Cert} (h : setup c = true) (x : ℝ) :
    curvSum W c.scale c.shells x ≤ (curvature:ℝ) := by
  simp only [setup,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  apply (curv_sum_le W h.1.1.1.1.1 h.1.1.1.1.2 x).trans
  rw [div_le_iff₀ (pow_pos rs_pos _)]
  have a := (Nat.cast_le (α:=ℝ)).mpr h.1.2
  simpa only [Nat.cast_mul,Nat.cast_pow,terms] using a

theorem safe_bound {l r : Nat} (hlr : l ≤ r) {v : Int} (h : safe (r-l) v = true) :
    (curvature:ℝ)*(arg r-arg l)^2/8 ≤ (v:ℝ)/factor := by
  simp only [safe,decide_eq_true_eq] at h
  have a := (Int.cast_le (R:=ℝ)).mpr h
  push_cast [hlr] at a
  unfold arg
  rw [← sub_div, div_pow]
  have hs := steps_pos
  have hf := factor_pos
  field_simp
  linarith only [a]

theorem cover_sound (W : Wave) {tbl : Table} (hv : validate tbl = true)
    (hs : tbl.size = Radial.length) {c : Cert} (h : setup c = true)
    (n l r : Nat) (hlr : l ≤ r) (hu : r ≤ stop*steps)
    (ok : cover tbl (terms c) n l r (slack tbl (terms c) l) (slack tbl (terms c) r) = true)
    {t : ℝ} (ht : t ∈ Set.Icc (arg l) (arg r)) : (A:ℝ) ≤ kernel c W.J t := by
  have segment {l r : ℕ} (hr : l ≤ r) (hb : r ≤ stop * steps)
      (hx : t ∈ Set.Icc (arg l) (arg r))
      (yes : (safe (r-l) (slack tbl (terms c) l) &&
        safe (r-l) (slack tbl (terms c) r)) = true) : (A:ℝ) ≤ kernel c W.J t := by
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp yes
    exact interpolate (f:=kernel c W.J) (g:=slopeSum W c.scale c.shells)
      (fun x => (diff_sum W c.scale c.shells x).1)
      (fun x => (diff_sum W c.scale c.shells x).2)
      (Nat.cast_nonneg _) (kernel_curvature W h) hx
      ((safe_bound hr a).trans (slack_le W hv hs h (hr.trans hb)))
      ((safe_bound hr b).trans (slack_le W hv hs h hb))
  induction n generalizing l r with
  | zero =>
    rw [cover] at ok
    split at ok
    · exact segment hlr hu ht (by assumption)
    · contradiction
  | succ n ih =>
    rw [cover] at ok
    split at ok
    · exact segment hlr hu ht (by assumption)
    · simp only [Bool.and_eq_true] at ok
      rcases le_total t (arg ((l+r)/2)) with ht'|ht'
      · exact ih l ((l+r)/2) (by omega) (by omega) ok.1 ⟨ht.1,ht'⟩
      · exact ih ((l+r)/2) r (by omega) hu ok.2 ⟨ht',ht.2⟩

theorem cells_cover {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ (stop:ℝ)) :
    ∃ i ∈ List.range stop, t ∈ Set.Icc (arg (i*steps)) (arg ((i+1)*steps)) := by
  have step (i : Nat) : arg (i*steps) = (i:ℝ) := by
    unfold arg; rw [Nat.cast_mul,mul_div_cancel_right₀ _ steps_pos.ne']
  have lemma' (n : Nat) (hn : 0 < n) (bound : t ≤ (n:ℝ)) :
      ∃ i ∈ List.range n, (i:ℝ) ≤ t ∧ t ≤ ((i+1:Nat):ℝ) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hh : (n:ℝ) ≤ t
      · exact ⟨n,List.mem_range.mpr (by omega),hh,bound⟩
      · have hn' : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp [ht] at hh)
        obtain ⟨i,hi,hi'⟩ := ih hn' (le_of_not_ge hh)
        exact ⟨i, List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp hi)),hi'⟩
  obtain ⟨i,hi,left,right⟩ := lemma' stop (by decide) hu
  exact ⟨i,hi,by rw [step,step]; exact ⟨left,right⟩⟩

theorem verify_sound (W : Wave) {c : Cert} (ok : verify c = true) : Floor c W.J := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨h,hs⟩,hv⟩,cells⟩ := ok
  intro t ht
  rcases le_total t (stop:ℝ) with hu|hu
  · obtain ⟨i,hi,hi'⟩ := cells_cover ht hu
    exact cover_sound W hv hs h 16 (i*steps) ((i+1)*steps)
      (Nat.mul_le_mul_right steps (Nat.le_succ i))
      (Nat.mul_le_mul_right steps (List.mem_range.mp hi))
      (cells i hi) hi'
  · exact beyond W (envelope_one W hv (by rw [hs];decide)) h hu

end
end C100a.Radial
