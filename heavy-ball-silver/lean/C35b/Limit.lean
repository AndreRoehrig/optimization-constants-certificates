import C35b.Silver
import C35b.Hyperbolic

noncomputable section
namespace C35b
open Filter Set Real HeavyBallPEP.RecursiveGluing HeavyBallLowerBound
open scoped Topology

def loss (e : ℝ) := (1 + e) / (1 - e)
def rate (e : ℝ) := log (1 + √(1 + loss e)) / log 2

theorem rate_eq (e : ℝ) : rate e = (capacityNu (loss e))⁻¹ := by
  rw [capacityNu, inv_div, rate]

theorem rate_zero : rate 0 = silver := by
  simp [rate, loss, silver, one_add_one_eq_two]

theorem small_loss {q : ℝ} (hq : silver < q) :
    ∃ e ∈ Ioo (0:ℝ) (1/10), rate e < q := by
  have hc : ContinuousAt rate 0 := by
    unfold rate loss
    refine ContinuousAt.div_const (ContinuousAt.log ?_ ?_) _
    · apply ContinuousAt.add continuousAt_const
      apply ContinuousAt.sqrt
      exact continuousAt_const.add ((continuousAt_const.add continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) (show (1:ℝ) - 0 ≠ 0 by norm_num))
    · positivity
  have ha := (hc.eventually_lt continuousAt_const (show rate 0 < q by rwa [rate_zero]))
  have hb : ∀ᶠ x in 𝓝[>] (0:ℝ), rate x < q := ha.filter_mono nhdsWithin_le_nhds
  exact ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (show (0:ℝ) < 1/10 by norm_num))).and hb).exists

def scale (T : ℕ) : ℝ := T * (log T)^4

theorem scale_pos {T : ℕ} (ht : 1 < T) : 0 < scale T := by
  have ha : (1:ℝ) < T := by exact_mod_cast ht
  exact mul_pos (by linarith) (pow_pos (log_pos ha) 4)

theorem logT : Tendsto (fun T : ℕ => log T) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem loglog : Tendsto (fun T : ℕ => log (log T) / log T) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp logT

def normalized (T : ℕ) : ℝ := -log (error T) / log T

theorem normalized_lower (hp : ∀ᶠ T in atTop, 0 < error T) (p : ℝ) (h : p < silver) :
    ∀ᶠ T in atTop, p < normalized T := by
  have hc := (logT.const_div_atTop (log silverRho)).eventually_lt_const (sub_pos.mpr h)
  filter_upwards [hp, hc, eventually_gt_atTop 1] with T ht he hT
  have h1 : (1:ℝ) < T := by exact_mod_cast hT
  have h0 := zero_lt_one.trans h1
  have hb := log_le_log ht (silver_error hT.le)
  rw [log_div silverRho_pos.ne' (by positivity), log_rpow h0] at hb
  rw [div_lt_iff₀ (log_pos h1)] at he
  unfold normalized
  rw [lt_div_iff₀ (log_pos h1)]
  linarith

/-- Exact global bound required from the adversarial construction. -/
def GlobalBound : Prop :=
  ∀ e ∈ Ioo (0:ℝ) (1/10), ∃ b : ℝ, 0 < b ∧
    ∀ᶠ T : ℕ in atTop, ∀ S : List Step, S.length = T →
      b / scale T ^ rate e ≤ worst S

theorem GlobalBound.horizon (h : GlobalBound) (q : ℝ) (hq : silver < q) :
    ∃ p b : ℝ, p < q ∧ 0 < b ∧ ∀ᶠ T in atTop, b / scale T ^ p ≤ error T := by
  obtain ⟨e, he, heq⟩ := small_loss hq
  obtain ⟨b, hb, hw⟩ := h e he
  refine ⟨rate e,b,heq,hb,?_⟩
  filter_upwards [hw] with T hT using le_error hT

theorem GlobalBound.positive (h : GlobalBound) : ∀ᶠ T in atTop, 0 < error T := by
  obtain ⟨p,b,_,hb,he⟩ := h.horizon _ (lt_add_one silver)
  filter_upwards [he, eventually_gt_atTop 1] with T ht hT
  exact lt_of_lt_of_le (div_pos hb (rpow_pos_of_pos (scale_pos hT) p)) ht

theorem GlobalBound.upper (h : GlobalBound) (q : ℝ) (hq : silver < q) :
    ∀ᶠ T in atTop, normalized T < q := by
  obtain ⟨p,b,hpq,hb,he⟩ := h.horizon q hq
  have hc : Tendsto (fun T : ℕ =>
      p + (p * 4) * (log (log T) / log T) - log b / log T) atTop (𝓝 p) := by
    simpa using (tendsto_const_nhds (x := p) |>.add (loglog.const_mul (p*4))).sub
      (logT.const_div_atTop (log b))
  filter_upwards [he, hc.eventually_lt_const hpq, eventually_gt_atTop 1] with T ht hf hT
  have h1 : (1:ℝ) < T := by exact_mod_cast hT
  have h0 := zero_lt_one.trans h1
  have hl := log_pos h1
  have hb' := log_le_log (div_pos hb (rpow_pos_of_pos (scale_pos hT) p)) ht
  rw [log_div hb.ne' (rpow_pos_of_pos (scale_pos hT) _).ne',
    log_rpow (scale_pos hT), scale, log_mul h0.ne' (pow_ne_zero _ hl.ne'), log_pow] at hb'
  refine lt_of_le_of_lt ?_ hf
  unfold normalized
  field_simp
  push_cast at hb'
  linarith

theorem GlobalBound.limit (h : GlobalBound) :
    Tendsto normalized atTop (𝓝 silver) :=
  tendsto_order.2 ⟨normalized_lower h.positive, h.upper⟩

theorem GlobalBound.exact (h : GlobalBound) :
    exponent = log (1 + √2) / log 2 := h.limit.liminf_eq

end C35b
