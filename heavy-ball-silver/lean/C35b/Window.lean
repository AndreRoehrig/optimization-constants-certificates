import C35b.Sparse
noncomputable section
namespace C35b.Grid

def top (R : ℕ → ℝ) (A B N : ℕ) : ℝ := 10*N*(1+(R B-R A))
def window (D : Grid) (R : ℕ → ℝ) (A B N i : ℕ) :=
  if B < i then top R A B N else if i < A+N then 0
  else 1+(D.pot R N (i-N)-D.pot R N A)

variable {D : Grid} {A B N i j L : ℕ} {R : ℕ → ℝ}
variable (K : Budget D R A B) (hAB : A ≤ B)
include K hAB

theorem one_top (hn : 1 ≤ N) : 1 ≤ top R A B N := by
  have hp : (1:ℝ) ≤ N := by exact_mod_cast hn
  unfold top
  linarith [mul_nonneg (zero_le_one.trans hp) (sub_nonneg.mpr (K.mono hAB))]

theorem interior (hn : 1 ≤ N) (hi : A+N ≤ i) (hj : i ≤ B) :
    1 ≤ D.window R A B N i ∧ D.window R A B N i ≤ top R A B N-1 := by
  rw [window,ite_eq_right (not_lt.mpr hj),ite_eq_right (not_lt.mpr hi)]
  have hp : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h := (pot_mono K le_rfl (show A ≤ i-N by omega)
    (by omega : i-N+N ≤ B)).2.2
  have hv := pot_dist (N := N) K (show A ≤ i-N by omega)
  have hh := mul_le_mul_of_nonneg_left
    (sub_le_sub (K.mono (by omega : i-N+N ≤ B)) (le_refl (R A))) (show 0 ≤ 3*(N:ℝ)+2 by positivity)
  unfold top
  have hr := sub_nonneg.mpr (K.mono hAB)
  constructor
  · linarith
  · linarith [D.capped N (i-N),D.dur_nn N A,le_mul_of_one_le_left hr hp]

theorem right_window (hn : 1 ≤ N) (hi : A+N ≤ i) :
    1 ≤ D.window R A B N i ∧ D.window R A B N i ≤ top R A B N := by
  rcases le_or_gt i B with h|h
  · have ht := interior K hAB hn hi h
    exact ⟨ht.1,by linarith [ht.2]⟩
  · rw [window,ite_eq_left h]
    exact ⟨one_top K hAB hn,le_rfl⟩

theorem left_window (hn : 1 ≤ N) (hi : i ≤ B) :
    0 ≤ D.window R A B N i ∧ D.window R A B N i ≤ top R A B N-1 := by
  rcases lt_or_ge i (A+N) with h|h
  · rw [window,ite_eq_right (not_lt.mpr hi),ite_eq_left h]
    exact ⟨le_rfl,sub_nonneg.mpr (one_top K hAB hn)⟩
  · have ht := interior K hAB hn h hi
    exact ⟨zero_le_one.trans ht.1,ht.2⟩

theorem window_range (hn : 1 ≤ N) (i) :
    0 ≤ D.window R A B N i ∧ D.window R A B N i ≤ top R A B N := by
  rcases le_or_gt i B with h|h
  · have ht := left_window K hAB hn h
    exact ⟨ht.1,by linarith [ht.2]⟩
  · rw [window,ite_eq_left h]
    exact ⟨zero_le_one.trans (one_top K hAB hn),le_rfl⟩

theorem window_mono (hn : 1 ≤ N) : Monotone (D.window R A B N) := by
  intro i j h
  rcases le_or_gt j B with hj|hj
  · rcases lt_or_ge i (A+N) with hi|hi
    · rw [window,ite_eq_right (not_lt.mpr (h.trans hj)),ite_eq_left hi]
      exact (window_range K hAB hn j).1
    · simp only [window,not_lt.mpr hj,not_lt.mpr (h.trans hj),not_lt.mpr hi,
        not_lt.mpr (hi.trans h),ite_false]
      linarith [(pot_mono K (by omega : A ≤ i-N) (by omega : i-N ≤ j-N)
        (by omega : j-N+N ≤ B)).2.2]
  · rw [window.eq_def (i := j),ite_eq_left hj]
    exact (window_range K hAB hn i).2

theorem fee (hl : 0 < L) (ha : A ≤ i) (hi : i ≤ B) (hd : 1 < L*D.mass i (i+L)) :
    tolerance ≤ D.window R A B (span L) (i+3*span L) - D.window R A B (span L) i := by
  let N := span L
  have hn : 1000000 ≤ N := by unfold N span pad; omega
  have hh : 1 ≤ N := by omega
  have ht : tolerance ≤ 1 := by linarith [tol_small]
  change tolerance ≤ D.window R A B N (i+3*N)-D.window R A B N i
  rcases lt_or_ge B (i+3*N) with h|h
  · rw [window.eq_def (i := i+3*N),ite_eq_left h]
    linarith [(left_window K hAB hh hi).2]
  rcases lt_or_ge i (A+N) with hx|hx
  · rw [window.eq_def (i := i),ite_eq_right (not_lt.mpr hi),ite_eq_left hx]
    linarith [(right_window K hAB hh (by omega : A+N ≤ i+3*N)).1]
  let u := i-pad*L
  have hu : u+pad*L = i ∧ i-N ≤ u ∧ u ≤ i := by unfold u; unfold N span pad at hx ⊢; omega
  have hw : ¬ D.pot R N (u+2*N)-D.pot R N u < tolerance := by
    intro hp
    have hq : Quiet D R A B N u := ⟨K,by omega,by omega,hn,hp⟩
    have hs := sparse hq hl
    rw [hu.1] at hs
    linarith
  rw [window.eq_def (i := i),ite_eq_right (not_lt.mpr hi),ite_eq_right (not_lt.mpr hx),
    window,ite_eq_right (not_lt.mpr h),ite_eq_right (by omega : ¬ i+3*N < A+N)]
  have hp := (pot_mono K (by omega : A ≤ i-N) hu.2.1 (by omega : u+N ≤ B)).2.2
  have hv := (pot_mono K (by omega : A ≤ u+2*N) (by omega : u+2*N ≤ i+3*N-N)
    (by omega : i+3*N-N+N ≤ B)).2.2
  linarith
end C35b.Grid
