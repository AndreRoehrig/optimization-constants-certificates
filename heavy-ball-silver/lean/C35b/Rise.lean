import C35b.Wronskian
noncomputable section
namespace C35b.Grid
variable {D : Grid} {μ P : ℝ} {a b i j u : ℕ}

theorem locate (D : Grid) (u : ℕ) {t : ℝ} (h : D.x u ≤ t) :
    ∃ k, u ≤ k ∧ t ≤ D.x k ∧ D.x k ≤ t+1 := by
  classical
  have he : ∃ k, t ≤ D.x k := by obtain ⟨j,_,hj⟩ := D.beyond u t; exact ⟨j,hj.le⟩
  let k := Nat.find he
  have hk : t ≤ D.x k := Nat.find_spec he
  have hu := D.inc.le_iff_le.mp (h.trans hk)
  refine ⟨k,hu,hk,?_⟩
  by_cases h0 : k = u
  · rw [h0]; linarith
  have hp : D.x (k-1) < t := not_le.mp (Nat.find_min he (show k-1 < k by omega))
  have hh := D.hi (k-1)
  rw [Nat.sub_add_cancel (by omega)] at hh
  linarith

namespace Pulse
variable {z : D.Pulse μ u} {p : D.Pulse μ a} {q : D.Pulse μ b}

theorem early_speed (r : z.Return) (s : p.Return)
    (hp : 10000 ≤ P) (hr : P-1 ≤ r.len) (hs : P-1 ≤ s.len)
    (ht : 40*P ≤ 100*(D.x a-D.x u))
    (h : a ≤ i) (hc : 10*(D.x i-D.x u) ≤ 5*P+P/10) :
    1/2 ≤ p.v i := by
  unfold Return.len at hr hs
  have hu : u < a := D.inc.lt_iff_lt.mp (by linarith)
  have hi : i < r.n := D.inc.lt_iff_lt.mp (by linarith [r.upper])
  have hi' : i < s.n := D.inc.lt_iff_lt.mp (by linarith [s.upper])
  have hw := wronskian z p h (fun k hk hk' => r.nn (hu.le.trans hk) (hk'.trans hi))
    (fun k hk hk' => s.nn hk (hk'.trans hi'))
  have hz := r.before i (hu.trans_le h) hi
  have hy := s.nn h hi'
  have h1 : 4*z.y i ≤ 5*z.y a + z.y i/10 := by
    have hz' := z.flow.tangent z.gn a i
    have hy' := r.before a hu (h.trans_lt hi)
    have hv : P*z.v a ≤ 5/2*z.y a := by
      rcases le_total (z.v a) 0 with h0|h0
      · linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ P by linarith) h0]
      · linarith [mul_le_mul_of_nonneg_right ht h0, (z.flow.chord z.gn hu.le).1,z.initial]
    rcases le_total (z.v a) 0 with h0|h0
    · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (D.inc.monotone h)) h0]
    · linarith [mul_le_mul_of_nonneg_right (show 100*(D.x i-D.x a) ≤ 11*P by linarith) h0]
  have h2 : -(z.y i/4) ≤ z.v i * p.y i := by
    rcases le_total 0 (z.v i) with h0|h0
    · linarith [mul_nonneg h0 hy]
    · linarith [mul_le_mul_of_nonpos_left (show 4*p.y i ≤ r.finish-D.x i by
        linarith [p.up i]) h0,r.support i]
  apply le_of_mul_le_mul_left _ hz
  linarith

theorem early (r : z.Return) (s : p.Return)
    (hp : 10000 ≤ P) (hr : P-1 ≤ r.len) (hs : P-1 ≤ s.len)
    (ht : 40*P ≤ 100*(D.x a-D.x u))
    (h : a ≤ j) (h' : j ≤ i) (hc : 10*(D.x i-D.x u) ≤ 5*P+P/10) :
    (D.x i-D.x j)/2 ≤ p.y i-p.y j := by
  have hv := early_speed r s hp hr hs ht (h.trans h') hc
  linarith [(p.flow.chord p.gn h').1,mul_le_mul_of_nonneg_left hv
    (sub_nonneg.mpr (D.inc.monotone h'))]

theorem Return.taper (s : p.Return) (hi' : j ≤ i) (he : i < s.n) :
    (s.finish-D.x i)*p.y j ≤ (s.finish-D.x j)*p.y i := by
  have h := p.flow.tangent p.gn i j
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (s.prior he).le),
    mul_nonneg (sub_nonneg.mpr (D.inc.monotone hi')) (s.support i)]

structure Phase (r : z.Return) (s : p.Return) (t : q.Return) (P : ℝ) : Prop where
  big : 10000 ≤ P
  prev : P-1 ≤ r.len
  one : P-1 ≤ s.len
  close : s.len ≤ P+1
  two : P-1 ≤ t.len
  near : t.len ≤ P+1
  a₀ : 40*P ≤ 100*(D.x a-D.x u)
  a₁ : 100*(D.x a-D.x u) ≤ 41*P
  b₀ : 45*P ≤ 100*(D.x b-D.x u)
  b₁ : 100*(D.x b-D.x u) ≤ 46*P
end Pulse
end C35b.Grid
