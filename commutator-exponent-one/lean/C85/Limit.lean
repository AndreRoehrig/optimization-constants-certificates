module

public import C85.Quantitative
public import C85.Lower
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
open Filter Topology Real Optim.Commutators
namespace C85

/-- Dimension and scale chosen after fixing the number of matched orders. -/
theorem size {K : ℕ} (hk : 1 ≤ K) {A ε : ℝ} (ha : 1 ≤ A) (he : 0 < ε)
    (hL : 1 ≤ log (1/ε)) (hA : log A + 3*log 33 ≤ log (1/ε)) :
    ∃ (n : ℕ) (p : ℝ), 2 ≤ n ∧ 1 ≤ p ∧ (n:ℝ) ≤ p^K ∧
      A*n*p^2*(1/2:ℝ)^n ≤ ε ∧
      log (A*n*p^2) ≤ log A + 3*log 33 + (1+2/(K:ℝ))*log (log (1/ε)) := by
  let L := log (1/ε)
  change 1 ≤ L at hL
  change log A + 3*log 33 ≤ L at hA
  let n := ⌈32*L⌉₊
  have hl : 32*L ≤ (n:ℝ) := Nat.le_ceil _
  have hu : (n:ℝ) ≤ 33*L := by
    have : (n:ℝ) < 32*L+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hn : 2 ≤ n := by exact_mod_cast (by linarith : (2:ℝ) ≤ n)
  have hn' : (0:ℝ) < n := by linarith
  have ha' : 0 < A := by linarith
  have hL' : 0 < L := by linarith
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hk0 : (0:ℝ) < K := by linarith
  let p := exp (log n / K)
  have hlog : 0 ≤ log n := log_nonneg (by linarith)
  have hp : 1 ≤ p := one_le_exp_iff.mpr (div_nonneg hlog hk0.le)
  have hpk : p^K = n := by
    unfold p
    rw [← exp_nat_mul,mul_div_cancel₀ _ hk0.ne', exp_log hn']
  have hb : log (n:ℝ) ≤ log 33 + log L :=
    (log_le_log hn' hu).trans (log_mul (by norm_num : (33:ℝ) ≠ 0) hL'.ne').le
  have h2 : (2:ℝ)/K ≤ 2 := div_le_self (by norm_num) hk'
  have h3 : log (A*n*p^2) = log A + (1+2/(K:ℝ))*log n := by
    rw [log_mul (by positivity) (by positivity), log_mul ha'.ne' hn'.ne', log_pow]
    unfold p
    rw [log_exp]
    push_cast; ring
  have h4 : log (A*n*p^2) ≤ log A + 3*log 33 + (1+2/(K:ℝ))*log L := by
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ 2/(K:ℝ) by positivity),
      mul_le_mul_of_nonneg_right h2 (log_nonneg (show (1:ℝ) ≤ 33 by norm_num))]
  refine ⟨n,p,hn,hp,hpk.ge,?_,h4⟩
  have h5 : log (A*n*p^2) ≤ 4*L := by
    nlinarith [mul_le_mul_of_nonneg_right h2 (log_nonneg hL), log_le_sub_one_of_pos hL']
  have h6 : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
  have h7 : log ε = -L := by simp [L]
  apply (log_le_log_iff (by positivity) he).mp
  rw [log_mul (by positivity) (by positivity),log_pow,one_div, log_inv,h7]
  nlinarith [mul_le_mul_of_nonneg_left h6 hn'.le]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem log_top : Tendsto (fun ε : ℝ => log (1/ε)) (𝓝[>] 0) atTop := by
  have inv : Tendsto (fun ε : ℝ => 1/ε) (𝓝[>] 0) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  exact tendsto_log_atTop.comp inv

theorem sandwich (hH : ¬ Module.Finite ℂ H) (K : ℕ) (hk : 1 ≤ K) :
    ∃ B : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 < m_H H ε ∧ log (log (1/ε)) - log 2 ≤ log (m_H H ε) ∧
      log (m_H H ε) ≤ B + (1+2/(K:ℝ))*log (log (1/ε)) := by
  have : Nontrivial H := not_subsingleton_iff_nontrivial.mp
    (fun h => hH (by have := h; infer_instance))
  obtain ⟨A,ha,h⟩ := quantitative K hk
  refine ⟨log A + 3*log 33,?_⟩
  have hep : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hel : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [hep,hel, log_top.eventually (eventually_ge_atTop 1),
    log_top.eventually (eventually_ge_atTop (log A + 3*log 33))] with ε he hel h1 h2
  obtain ⟨n,p,hn,hp,hpn,her,hup⟩ := size hk ha he h1 h2
  obtain ⟨D,X,hd,hx⟩ := h H hH n hn p hp hpn
  let S := {r : ℝ | ∃ D X : Op H, ‖Optim.Commutators.commutator D X - 1‖ ≤ ε ∧ r = ‖D‖*‖X‖}
  have hi : ‖D‖*‖X‖ ∈ S := ⟨D,X,hd.trans her,rfl⟩
  have low : ∀ r ∈ S, log (1/ε)/2 ≤ r := by
    rintro _ ⟨d,x,hx,rfl⟩
    exact popa d x he hel hx
  have hlow : log (1/ε)/2 ≤ m_H H ε := le_csInf (s := S) ⟨_,hi⟩ low
  have hhigh : m_H H ε ≤ A*n*p^2 := (csInf_le (s := S) ⟨_,low⟩ hi).trans hx
  have hl : 0 < log (1/ε) := lt_of_lt_of_le zero_lt_one h1
  have hp' : 0 < m_H H ε := lt_of_lt_of_le (by positivity) hlow
  refine ⟨hp',?_, (log_le_log hp' hhigh).trans hup⟩
  rw [← log_div hl.ne' (by norm_num)]
  exact log_le_log (by positivity) hlow

theorem exponent_limit (hH : ¬ Module.Finite ℂ H) :
    Tendsto (fun ε : ℝ => log (m_H H ε) / log (log (1/ε))) (𝓝[>] 0) (𝓝 1) := by
  have htop : Tendsto (fun ε : ℝ => log (log (1/ε))) (𝓝[>] 0) atTop :=
    tendsto_log_atTop.comp log_top
  have hpos := htop.eventually (eventually_gt_atTop 0)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨_,h⟩ := sandwich hH 1 le_rfl
    have hg := htop.eventually (eventually_gt_atTop (log 2 / (1-a)))
    filter_upwards [h,hg,hpos] with ε he hg hp
    rw [lt_div_iff₀ hp]
    have h1 := (div_lt_iff₀ (by linarith : 0 < 1-a)).mp hg
    linarith [he.2.1]
  · intro a ha
    obtain ⟨K,hK⟩ := exists_nat_gt (2 / (a-1))
    have hp : (0:ℝ) < K := lt_trans (div_pos (by norm_num) (by linarith)) hK
    have hs : 1 + 2 / (K:ℝ) < a := by
      rw [← lt_sub_iff_add_lt', div_lt_iff₀ hp]
      rw [div_lt_iff₀ (by linarith)] at hK
      linarith
    obtain ⟨B,h⟩ := sandwich hH K (by exact_mod_cast hp)
    have hg := htop.eventually (eventually_gt_atTop (B / (a-(1+2/(K:ℝ)))))
    filter_upwards [h,hg,hpos] with ε he hg hp'
    rw [div_lt_iff₀ hp']
    rw [div_lt_iff₀ (by linarith)] at hg
    linarith [he.2.2]

theorem exact_exponent (hH : ¬ Module.Finite ℂ H) : C85a H = 1 :=
  (exponent_limit hH).limsup_eq

end C85
