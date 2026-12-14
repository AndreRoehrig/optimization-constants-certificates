import C35b.Padding

/- Link the checkpoint payoff to the exact liminf in the problem definition. -/
noncomputable section
namespace C35b
open Filter HeavyBallLowerBound Real
open scoped Topology

def Adversaries : Prop :=
  ∀ e ∈ Set.Ioo (0:ℝ) (1/10), ∃ K A : ℝ, 0 < K ∧ 0 < A ∧
    ∀ᶠ T : ℕ in atTop, ∀ S : List Step, S.length = T → worst S ≤ 1 →
      ∃ (N : ℕ) (g a : Selection.Seq), 0 < N ∧ (∀ i, 1 ≤ g i) ∧
        Selection.Nonnegative a ∧ (∑ i ∈ Finset.Ico 0 N, g i) ≤ A * scale T ∧
        Selection.Witness (loss e) K (worst S) g a 0 N

theorem loss_pos {e : ℝ} (he : e ∈ Set.Ioo (0:ℝ) (1/10)) : 0 < loss e :=
  div_pos (by linarith [he.1]) (by linarith [he.2])

theorem scale_large : ∀ᶠ T in atTop, 1 ≤ scale T := by
  filter_upwards [eventually_ge_atTop (1:ℕ), logT.eventually (eventually_ge_atTop 1)]
    with T hT hl
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hT : (1:ℝ) ≤ (T:ℝ)) (one_le_pow₀ hl)

theorem Adversaries.toGlobalBound (h : Adversaries) : GlobalBound := by
  intro e he
  obtain ⟨K,A,hK,hA,hf⟩ := h e he
  have hc := loss_pos he
  let p := (capacityNu (loss e))⁻¹
  let C := ((2:ℝ)^p)^2 * A^p
  have hp : 0 < p := inv_pos.mpr (Selection.nu_pos hc)
  have hC : 0 < C := by unfold C; positivity
  let b := min 1 (4*K/C)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b,hb,?_⟩
  filter_upwards [hf,scale_large] with T hT hlarge
  intro S hS
  have hx := zero_lt_one.trans_le hlarge
  rw [rate_eq]
  change b / scale T ^ p ≤ worst S
  by_cases hm : worst S ≤ 1
  · obtain ⟨N,g,a,hN,hg,ha,hbnd,hw⟩ := hT S hS hm
    have hg' : Selection.Positive g := fun i => zero_lt_one.trans_le (hg i)
    have hcap : Selection.cap (loss e) g 0 N ≤ A^p * scale T ^ p := by
      rw [← mul_rpow hA.le hx.le]
      exact rpow_le_rpow (Selection.mass_pos _ hg' hN).le
        ((Selection.mass_le_sum hc hg 0 N).trans hbnd) hp.le
    have h4 := Selection.payoff hc hg' ha hN hK hw
    apply (div_le_iff₀ (by positivity)).mpr
    refine (min_le_right _ _).trans ((div_le_iff₀ hC).mpr ?_)
    refine h4.trans ?_
    have h0 := worst_nonneg S
    calc
      _ ≤ worst S * ((2:ℝ)^p)^2 * (A^p * scale T ^ p) :=
        mul_le_mul_of_nonneg_left hcap (by positivity)
      _ = _ := by unfold C; ring
  · have h1 : 1 ≤ scale T ^ p := one_le_rpow hlarge hp.le
    exact (div_le_self hb.le h1).trans ((min_le_left _ _).trans (le_of_not_ge hm))

theorem Adversaries.exponent_eq (h : Adversaries) : exponent = log (1 + √2) / log 2 :=
  h.toGlobalBound.exact

end C35b
