import C35b.Return
noncomputable section
namespace C35b.Grid.Pulse
variable {D : Grid} {μ : ℝ} {a b i j : ℕ} {p : D.Pulse μ a} {q : D.Pulse μ b}

theorem wronskian (p : D.Pulse μ a) (q : D.Pulse μ b) (hi : b ≤ i)
    (hp : ∀ k, b ≤ k → k < i → 0 ≤ p.y k) (hq : ∀ k, b ≤ k → k < i → 0 ≤ q.y k) :
    p.y i * q.v i - p.v i * q.y i = p.y b := by
  induction i,hi using Nat.le_induction with
  | base => rw [q.start,q.initial]; ring
  | succ i hi ih =>
    have h := ih (fun k hk he => hp k hk (by omega)) (fun k hk he => hq k hk (by omega))
    rw [p.flow.drift,q.flow.drift,p.flow.kick,q.flow.kick,max_eq_right (hp _ hi (by omega)),
      max_eq_right (hq _ hi (by omega))]
    linarith

theorem nonneg (p : D.Pulse μ a) (hi : a ≤ i)
    (h : ∀ r : p.Return, i < r.n) : 0 ≤ p.y i := by
  rcases hi.eq_or_lt with rfl |hi
  · exact p.initial.ge
  by_contra! hn
  obtain ⟨r⟩ := p.result ⟨i,hi,hn.le⟩
  exact (r.before i hi (h r)).not_ge hn.le

theorem Return.nn (r : p.Return) (hi : a ≤ i) (he : i < r.n) : 0 ≤ p.y i :=
  p.nonneg hi fun s => s.uniq r ▸ he

theorem earlier (p : D.Pulse μ a) (r : q.Return) (ha : a < b) :
    ∃ s : p.Return, s.n ≤ r.n := by
  by_contra! hn
  have hw := wronskian p q r.after.le
    (fun k hk ht => p.nonneg (ha.le.trans hk) (fun s => lt_trans ht (hn s)))
    (fun k hk ht => r.nn hk ht)
  have hb : 0 < p.y b := by
    by_contra! h
    obtain ⟨s⟩ := p.result ⟨b,ha,h⟩
    exact (s.before b ha (lt_trans r.after (hn s))).not_ge h
  have hu := p.nonneg (ha.trans r.after).le hn
  have hl := p.nonneg (show a ≤ r.n-1 by have := r.after; omega) fun s => by have := hn s; omega
  have h0 := p.flow.drift (r.n-1)
  rw [Nat.sub_add_cancel (by have := r.after; omega)] at h0
  have hi : 0 ≤ p.y r.n + (r.finish - D.x r.n)*p.v r.n := by
    rcases le_total (p.v r.n) 0 with hv|hv
    · exact add_nonneg hu (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr r.upper) hv)
    · linarith [mul_nonneg (sub_nonneg.mpr r.lower.le) hv]
  rw [r.at_end] at hw
  have hh := mul_nonneg hi r.speed.le
  unfold Return.G at hw hh; linarith

theorem Return.delay (s : p.Return) (r : q.Return) (ha : a < b) (hb : b < s.n) :
    p.y b ≤ s.G * r.G * (r.finish - s.finish) := by
  obtain ⟨s',hh⟩ := earlier p r ha
  rw [s'.uniq s] at hh
  have hw := wronskian p q hb.le
    (fun k hk ht => s.nn (ha.le.trans hk) ht)
    (fun k hk ht => r.nn hk (lt_of_lt_of_le ht hh))
  have h1 := q.flow.drift (s.n-1)
  rw [Nat.sub_add_cancel (by have := s.after; omega)] at h1
  have he : q.y s.n + (s.finish - D.x s.n)*q.v s.n ≤ (r.finish-s.finish)*r.G := by
    have hv : 0 ≤ q.v s.n+r.G := by unfold G; linarith [q.dec hh]
    linarith [r.back s.n,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr s.upper) hv]
  rw [s.at_end] at hw
  have hh' := mul_le_mul_of_nonneg_left he s.speed.le
  unfold G at hw hh' ⊢
  linarith

theorem next_delay {t : D.Pulse μ (a+1)} (s : p.Return) (r : t.Return) :
    D.x (a+1)-D.x a ≤ s.G * r.G * (r.finish - s.finish) := by
  have h := s.delay r (Nat.lt_succ_self _) s.later
  rw [p.flow.drift,p.initial,p.free,zero_add,mul_one] at h
  exact h

end C35b.Grid.Pulse
