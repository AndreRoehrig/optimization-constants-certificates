import C35b.Overlap
noncomputable section
namespace C35b.Grid.Pulse.Phase
variable {D : Grid} {μ P : ℝ} {a b i j u : ℕ}
variable {z : D.Pulse μ u} {p : D.Pulse μ a} {q : D.Pulse μ b}
  {r : z.Return} {s : p.Return} {t : q.Return} (H : Phase r s t P)
include H

theorem spread (hi : i < s.n) (hb : b ≤ j) (h : j ≤ i) :
    D.x i - D.x j ≤ 10000000*(|p.y i-p.y j|+|q.y i-q.y j|) := by
  let Z := |p.y i-p.y j|+|q.y i-q.y j|
  have h1 := H.total_pos (h.trans_lt hi) hb
  have h2 := H.total_pos hi (hb.trans h)
  have hs := H.turn hi hb h
  rw [div_sub_div _ _ h2.ne' h1.ne',← mul_div_assoc,le_div_iff₀ (mul_pos h2 h1)] at hs
  have hh : q.y i*(p.y j+q.y j) - (p.y i+q.y i)*q.y j ≤ Z*(p.y j+q.y j) := by
    have hp := s.nn (H.later.le.trans hb) (h.trans_lt hi)
    have hq := t.nn hb (h.trans_lt (H.shared hi))
    have hx : q.y i-q.y j ≤ Z := (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
    have hy : p.y j-p.y i ≤ Z := by
      unfold Z; linarith [neg_le_abs (p.y i-p.y j),abs_nonneg (q.y i-q.y j)]
    linarith [mul_le_mul_of_nonneg_right hx hp,mul_le_mul_of_nonneg_right hy hq]
  have hp : 0 < P := by linarith [H.big]
  have hq := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1000*P by positivity)
  have hu := mul_le_mul_of_nonneg_left (H.height hi (hb.trans h)).1
    (sub_nonneg.mpr (D.inc.monotone h))
  change _ ≤ 10000000*Z
  apply le_of_mul_le_mul_right _ (mul_pos hp h1)
  linarith [mul_le_mul_of_nonneg_right hu h1.le]

theorem separate (hi : 0 < p.y i) (ha : a ≤ j) (hj : j < i) :
    D.x i - D.x j ≤ 10000000*(|max 0 (p.y i)-max 0 (p.y j)|+|max 0 (q.y i)-max 0 (q.y j)|) := by
  have he : i < s.n := by
    by_contra! hn
    exact hi.not_ge (p.coast s.after s.endpos hn).2.2
  rw [max_eq_right hi.le,max_eq_right (s.nn ha (hj.trans he))]
  rcases le_total b j with hb|hb
  · rw [max_eq_right (t.nn (hb.trans hj.le) (H.shared he)),
      max_eq_right (t.nn hb (hj.trans (H.shared he)))]
    exact H.spread he hb hj.le
  have hn := (q.init _ hb).1
  rw [max_eq_left (show q.y j ≤ 0 by linarith [D.inc.monotone hb]),sub_zero]
  rcases le_total (100*(D.x i-D.x u)) (51*P) with h|h
  · linarith [H.grows ha hj.le h,le_abs_self (p.y i-p.y j),
      abs_nonneg (max 0 (q.y i)),abs_nonneg (p.y i-p.y j)]
  · have hc := H.close
    unfold Return.len at hc
    linarith [le_abs_self (max 0 (q.y i)),le_max_right 0 (q.y i),
      H.tail he h,H.big,s.prior he, D.inc.monotone ha,abs_nonneg (p.y i-p.y j)]

theorem separate_sq (hi : 0 < p.y i) (ha : a ≤ j) (hj : j < i) :
    D.x i - D.x j ≤ 400000000000000*
      ((max 0 (p.y i)-max 0 (p.y j))^2+(max 0 (q.y i)-max 0 (q.y j))^2) := by
  let A := max 0 (p.y i)-max 0 (p.y j)
  let B := max 0 (q.y i)-max 0 (q.y j)
  have hu : D.x i - D.x j ≤ 10000000*(|A|+|B|) := H.separate hi ha hj
  have hk := D.sep hj
  have hs := pow_le_pow_left₀ (sub_nonneg.mpr (D.inc.monotone hj.le)) hu 2
  change D.x i - D.x j ≤ 400000000000000*(A^2+B^2)
  linarith [sq_abs A,sq_abs B,sq_nonneg (|A|-|B|),
    mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr (D.inc.monotone hj.le))]

end C35b.Grid.Pulse.Phase
