import C35b.Grid
noncomputable section
namespace C35b.Grid.Pulse
variable {D : Grid} {μ : ℝ} {a b i j : ℕ} (p : D.Pulse μ a)

def g (i) := μ * max 0 (p.y i)
theorem gn (i) : 0 ≤ p.g i := mul_nonneg p.pos.le (le_max_left _ _)
theorem dec : Antitone p.v := p.flow.dec p.gn
theorem initial : p.y a = 0 := by simpa using (p.init a le_rfl).1
theorem start : p.v a = 1 := (p.init a le_rfl).2
theorem free : p.v (a+1) = 1 := by simp [p.flow.kick, p.initial, p.start]
theorem up (i) : p.y i ≤ D.x i - D.x a := by
  simpa [p.initial,p.start] using p.flow.tangent p.gn a i
theorem down {i} (h : a < i) (hn : p.y i ≤ 0) : p.v i < 0 := by
  by_contra! hh
  have h1 : 0 < p.y (a+1) := by rw [p.flow.drift,p.initial,p.free,zero_add,mul_one]; exact D.gap a
  linarith [(p.flow.chord p.gn h).1, mul_nonneg (sub_nonneg.mpr (D.inc.monotone
    (show a+1 ≤ i from h))) hh]

theorem coast (h : a < i) (hn : p.y i ≤ 0) (hj : i ≤ j) :
    p.v j = p.v i ∧ p.y j = p.y i + (D.x j - D.x i)*p.v i ∧ p.y j ≤ 0 := by
  have hv := p.down h hn
  induction j,hj using Nat.le_induction with
  | base => simp [hn]
  | succ j _ ih =>
    have hk : p.v (j+1) = p.v i := by rw [p.flow.kick]; simp [max_eq_left ih.2.2,ih.1]
    rw [p.flow.drift,hk]
    exact ⟨rfl,by rw [ih.2.1]; ring,
      (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (D.gap j).le hv.le)).trans ih.2.2⟩

structure Return where
  n : ℕ
  after : a < n
  before : ∀ j, a < j → j < n → 0 < p.y j
  endpos : p.y n ≤ 0

theorem result (h : ∃ i, a < i ∧ p.y i ≤ 0) : Nonempty p.Return := by
  classical
  exact ⟨⟨Nat.find h,(Nat.find_spec h).1,fun j hj hn =>
    lt_of_not_ge (fun hn' => Nat.find_min h hn ⟨hj,hn'⟩),(Nat.find_spec h).2⟩⟩

theorem rising (h : ¬ Nonempty p.Return) {i : ℕ} (hi : a < i) : 0 < p.y i :=
  lt_of_not_ge (fun hn => h (p.result ⟨i,hi,hn⟩))

variable {p}
namespace Return
variable (r : p.Return)
theorem uniq (q : p.Return) : r = q := by
  have he : r.n = q.n := by
    rcases lt_trichotomy r.n q.n with h|h|h
    · exact False.elim ((q.before r.n r.after h).not_ge r.endpos)
    · exact h
    · exact False.elim ((r.before q.n q.after h).not_ge q.endpos)
  cases r; cases q; congr

def G := -p.v r.n
def finish := D.x r.n + p.y r.n / r.G
def len := r.finish - D.x a
theorem speed : 0 < r.G := neg_pos.mpr (p.down r.after r.endpos)
theorem at_end : p.y r.n = (r.finish-D.x r.n)*r.G := by
  rw [finish,add_sub_cancel_left, div_mul_cancel₀ _ r.speed.ne']
theorem upper : r.finish ≤ D.x r.n := by
  exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg r.endpos r.speed.le)
theorem later : a+1 < r.n := by
  have ha := r.after
  have he : a+1 ≠ r.n := by
    intro hh
    have := r.speed; unfold G at this
    rw [← hh,p.free] at this; linarith
  omega

theorem last : p.y (r.n-1) = (r.finish-D.x (r.n-1))*r.G := by
  have h0 := p.flow.drift (r.n-1)
  rw [Nat.sub_add_cancel (by have := r.after; omega),r.at_end] at h0
  unfold G at h0 ⊢; linarith

theorem lower : D.x (r.n-1) < r.finish := by
  have hn := r.later
  have h := r.before (r.n-1) (by omega) (by omega)
  rw [r.last] at h
  exact sub_pos.mp (pos_of_mul_pos_left h r.speed.le)

theorem time_pos : 0 < r.len :=
  sub_pos.mpr ((D.inc (show a < r.n-1 by have := r.later; omega)).trans r.lower)

theorem prior {i} (hi : i < r.n) : D.x i < r.finish :=
  lt_of_le_of_lt (D.inc.monotone (by omega : i ≤ r.n-1)) r.lower

theorem back (i : ℕ) : p.y i ≤ (r.finish-D.x i)*r.G := by
  have h := p.flow.tangent p.gn r.n i
  rw [r.at_end] at h
  unfold G at h ⊢; linarith

theorem after_eq {i} (hi : r.n ≤ i) : p.y i = (r.finish-D.x i)*r.G := by
  rw [(p.coast r.after r.endpos hi).2.1,r.at_end]; unfold G; ring

theorem support (i : ℕ) : 0 ≤ p.y i + (r.finish-D.x i)*p.v i := by
  have h := p.flow.tangent p.gn i r.n
  have h' := p.flow.tangent p.gn i (r.n-1)
  rw [r.at_end] at h
  rw [r.last] at h'
  rcases le_total (p.v i + r.G) 0 with hb|hb
  · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr r.upper) hb]
  · linarith [mul_nonneg (sub_nonneg.mpr r.lower.le) hb]

end Return
end C35b.Grid.Pulse
