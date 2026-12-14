import C35b.Benefit
noncomputable section
namespace C35b.Grid
open Finset Real
variable {D : Grid} {a A B N i j : ℕ} {R : ℕ → ℝ}

open Classical in
def dur (D : Grid) (N i : ℕ) : ℝ :=
  if h : Nonempty (D.wave i).Return then min h.some.len (N/4) else N/4

theorem cut (r : (D.wave i).Return) (N : ℕ) : D.dur N i = min r.len (N/4) := by
  unfold dur; rw [dite_eq_left (Nonempty.intro r),Pulse.Return.uniq (Nonempty.intro r).some r]

theorem capped (D : Grid) (N i) : D.dur N i ≤ N/4 := by
  unfold dur; split
  · exact min_le_right _ _
  · exact le_rfl

theorem dur_nn (D : Grid) (N i) : 0 ≤ D.dur N i := by
  unfold dur; split
  next h => exact le_min h.some.time_pos.le (by positivity)
  · positivity

theorem uncapped (h : D.dur N i < N/4) :
    ∃ r : (D.wave i).Return, r.len = D.dur N i ∧ r.n ≤ i+N := by
  unfold dur at h ⊢
  split at h
  next hh =>
    let r := hh.some
    rw [dite_eq_left hh,min_eq_left (show r.len ≤ N/4 by exact (lt_of_not_ge fun hn =>
      (not_le.mpr h) (le_min hn le_rfl)).le)]
    refine ⟨r,rfl,?_⟩
    have hp : r.len < N/4 := lt_of_not_ge fun hn => h.not_ge (le_min hn le_rfl)
    unfold Pulse.Return.len at hp
    have hl := D.lower (show i ≤ r.n-1 by have := r.after; omega)
    rw [Nat.cast_sub (show 1 ≤ r.n by have := r.after; omega),Nat.cast_one] at hl
    have hn : (r.n:ℝ) < (i:ℝ)+N+1 := by linarith [r.lower, Nat.cast_nonneg (α := ℝ) N]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hn : r.n < i+N+1)
  · exact False.elim (lt_irrefl _ h)

theorem gap_log (s : (D.wave i).Return) (t : (D.wave (i+1)).Return) :
    (D.x (i+1)-D.x i)*(-log s.G-log t.G) ≤ t.len-s.len := by
  have hp := mul_pos s.speed t.speed
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv,log_mul s.speed.ne' t.speed.ne'] at hl
  have hv := (div_le_iff₀' hp).mpr (Pulse.next_delay s t)
  rw [div_eq_mul_inv] at hv
  unfold Pulse.Return.len
  linarith [mul_le_mul_of_nonneg_left hl (D.gap i).le]

def driftCost (D : Grid) (R : ℕ → ℝ) (N i : ℕ) :=
  D.dur N (i+1)-D.dur N i+2*(R (i+1+N)-R i)

theorem drift_bound (K : Budget D R A B) (ha : A ≤ i) (hb : i+1+N ≤ B)
    (ht : D.dur N (i+1) < N/4) : 0 ≤ D.driftCost R N i ∧
      ∀ s : (D.wave i).Return, 1-s.G ≤ 2*D.driftCost R N i := by
  obtain ⟨t,hte,hnt⟩ := uncapped ht
  obtain ⟨s,hns⟩ := Pulse.earlier (D.wave i) t (Nat.lt_succ_self _)
  have hm : spring ≤ 1/4 := by linarith [spring_le]
  have hg : log s.G ≤ R (i+1+N)-R i :=
    (s.bound hm K ha (by omega)).trans (sub_le_sub (K.mono (by omega)) le_rfl)
  have hk : log t.G ≤ R (i+1+N)-R i :=
    (t.bound hm K (by omega) (by omega)).trans (sub_le_sub (K.mono hnt) (K.mono (by omega)))
  have hd : D.dur N i ≤ s.len := by rw [cut s]; exact min_le_left _ _
  have hr : 0 ≤ R (i+1+N)-R i := sub_nonneg.mpr (K.mono (by omega))
  have hu : (D.x (i+1)-D.x i)*(-log s.G-log t.G) ≤ D.dur N (i+1)-D.dur N i := by
    rw [← hte]; exact (gap_log s t).trans (sub_le_sub le_rfl hd)
  have hl := mul_le_mul_of_nonneg_left (add_le_add hg hk) (D.gap i).le
  have hj := mul_le_of_le_one_left hr (D.hi i)
  have hh : 0 ≤ D.driftCost R N i := by unfold driftCost; linarith
  refine ⟨hh,?_⟩
  intro s'
  rw [s'.uniq s]
  rcases le_total s.G 1 with h|h
  · unfold driftCost
    linarith [mul_le_mul_of_nonneg_left (add_le_add (log_le_sub_one_of_pos s.speed) hk)
      (D.gap i).le, mul_le_mul_of_nonneg_right (D.lo i) (sub_nonneg.mpr h)]
  · linarith

theorem drift_nn (K : Budget D R A B) (ha : A ≤ i) (hb : i+1+N ≤ B) :
    0 ≤ D.driftCost R N i := by
  rcases lt_or_ge (D.dur N (i+1)) (N/4) with h|h
  · exact (drift_bound K ha hb h).1
  unfold driftCost
  linarith [D.capped N i,K.mono (show i ≤ i+1+N by omega)]
end C35b.Grid
