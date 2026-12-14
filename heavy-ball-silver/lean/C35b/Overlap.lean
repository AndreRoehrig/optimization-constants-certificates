import C35b.Rise
noncomputable section
namespace C35b.Grid.Pulse.Phase
variable {D : Grid} {μ P : ℝ} {a b i j u : ℕ}
variable {z : D.Pulse μ u} {p : D.Pulse μ a} {q : D.Pulse μ b}
  {r : z.Return} {s : p.Return} {t : q.Return} (H : Phase r s t P)
include H

theorem later : a < b := D.inc.lt_iff_lt.mp (by linarith [H.a₁,H.b₀,H.big])

theorem lasts : s.finish + P/40 < t.finish := by
  have h := H.two; have h' := H.close
  unfold Return.len at h h'; linarith [H.a₁,H.b₀,H.big]

theorem shared (hi : i < s.n) : i < t.n :=
  D.inc.lt_iff_lt.mp (by linarith [s.prior hi,H.lasts,H.big,t.upper])

theorem grows (ha : a ≤ j) (hi : j ≤ i) (he : 100*(D.x i-D.x u) ≤ 51*P) :
    (D.x i-D.x j)/2 ≤ p.y i-p.y j :=
  early r s H.big H.prev H.one H.a₀ ha hi (by linarith)

theorem head : P/50 ≤ p.y b := by
  have hh := H.grows le_rfl H.later.le (by linarith [H.b₁,H.big])
  rw [p.initial] at hh; linarith [H.a₁,H.b₀]

theorem tail (hi : i < s.n) (he : 51*P ≤ 100*(D.x i-D.x u)) :
    P/10000 ≤ q.y i := by
  obtain ⟨k,hk,hh,hk'⟩ := D.locate b (show D.x b ≤ D.x u+49*P/100 by linarith [H.b₁,H.big])
  have hki : k ≤ i := D.inc.le_iff_le.mp (by linarith [H.big])
  have hg := early r t H.big H.prev H.two (by linarith [H.b₀,H.big]) le_rfl hk
    (by linarith [H.big])
  rw [q.initial] at hg
  have hq : P/100 ≤ q.y k := by linarith [H.b₁,H.big]
  have ht := H.near
  unfold Return.len at ht
  have ht' : t.finish - D.x k ≤ 2*P := by linarith [H.big,D.inc.monotone hk]
  have hv : P/40 ≤ t.finish-D.x i := by linarith [s.prior hi,H.lasts]
  apply le_of_mul_le_mul_left _ (show 0 < P by linarith [H.big])
  linarith [sq_nonneg P,t.taper hki (H.shared hi),mul_le_mul_of_nonneg_right ht' (t.nn (hk.trans hki) (H.shared hi)),
    mul_le_mul hv hq (by linarith [H.big]) (by linarith [H.big])]

theorem height (hi : i < s.n) (hb : b ≤ i) :
    P/10000 ≤ p.y i+q.y i ∧ p.y i+q.y i ≤ 4*P := by
  have hp := H.big
  have ha := H.later.le.trans hb
  have hs := s.nn ha hi
  have ht := t.nn hb (H.shared hi)
  constructor
  · rcases le_total (100*(D.x i-D.x u)) (51*P) with h|h
    · linarith [H.grows le_rfl ha h,p.initial,H.a₁,H.b₀,D.inc.monotone hb]
    · linarith [H.tail hi h]
  · have hh := H.close
    unfold Return.len at hh
    linarith [s.prior hi,p.up i,q.up i,D.inc H.later]

theorem total_pos (hi : i < s.n) (hb : b ≤ i) : 0 < p.y i+q.y i :=
  lt_of_lt_of_le (by linarith [H.big]) (H.height hi hb).1

theorem turn (hi : i < s.n) (hb : b ≤ j) (h : j ≤ i) :
    D.x i - D.x j ≤ 1000*P*(q.y i/(p.y i+q.y i)-q.y j/(p.y j+q.y j)) := by
  induction i,h using Nat.le_induction with
  | base => simp
  | succ i h ih =>
    have hi' : i < s.n := by omega
    have hb' := hb.trans h
    have hb'' := hb'.trans (Nat.le_succ i)
    have h1 := H.total_pos hi' hb'
    have h2 := H.total_pos hi hb''
    have hv := wronskian p q hb''
      (fun k hk he => s.nn (H.later.le.trans hk) (he.trans hi))
      (fun k hk he => t.nn hk (he.trans (H.shared hi)))
    have hd : q.y (i+1)*(p.y i+q.y i)-q.y i*(p.y (i+1)+q.y (i+1)) =
        (D.x (i+1)-D.x i)*p.y b := by
      rw [p.flow.drift,q.flow.drift] at hv ⊢
      linear_combination (D.x (i+1)-D.x i)*hv
    have hs : D.x (i+1)-D.x i ≤
        1000*P*(q.y (i+1)/(p.y (i+1)+q.y (i+1))-q.y i/(p.y i+q.y i)) := by
      rw [div_sub_div _ _ h2.ne' h1.ne',mul_comm _ (q.y i),hd,← mul_div_assoc,le_div_iff₀ (mul_pos h2 h1)]
      have hp : 0 < P := by linarith [H.big]
      have hk := mul_le_mul (H.height hi hb'').2 (H.height hi' hb').2 h1.le (by positivity)
      have hl : (p.y (i+1)+q.y (i+1))*(p.y i+q.y i) ≤ 1000*P*p.y b := by
        linarith [mul_le_mul_of_nonneg_left H.head hp.le,sq_nonneg P]
      linarith [mul_le_mul_of_nonneg_left hl (D.gap i).le]
    linarith [ih hi']

end C35b.Grid.Pulse.Phase
