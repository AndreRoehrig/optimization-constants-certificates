import C89d.Catalogue
import Mathlib.Order.LiminfLimsup

namespace C89d
open Filter
open scoped Topology BigOperators
noncomputable section

def minimumDensity (n : ℕ) : ℝ := ⨅ G : SimpleGraph (Fin n), density G

theorem density_between {n : ℕ} (G : SimpleGraph (Fin n)) : 0 ≤ density G ∧ density G ≤ 2 := by
  classical
  have h := red_colour G
  have hlo (v : InjectiveTuples n) : 0 ≤ mono G v.val :=
    add_nonneg (kernel_between h 7 v.val).1 (kernel_between h.flip 7 v.val).1
  have hhi (v : InjectiveTuples n) : mono G v.val ≤ 2 := by
    unfold mono; linarith [(kernel_between h 7 v.val).2, (kernel_between h.flip 7 v.val).2]
  have hu : (∑ v : InjectiveTuples n, mono G v.val) ≤ 2 * (n.descFactorial 7:ℝ) := by
    calc
      _ ≤ ∑ _ : InjectiveTuples n, (2:ℝ) := Finset.sum_le_sum fun v _ => hhi v
      _ = _ := by simp [card_injectiveTuples,mul_comm]
  unfold density
  refine ⟨div_nonneg (Finset.sum_nonneg fun v _ => hlo v) (Nat.cast_nonneg _), ?_⟩
  by_cases hz : n.descFactorial 7 = 0
  · rw [hz,Nat.cast_zero,div_zero]; norm_num
  · exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hz)).mpr hu

theorem minimum_between (n : ℕ) : 0 ≤ minimumDensity n ∧ minimumDensity n ≤ 2 := by
  have lower : BddBelow (Set.range (density (n:=n))) := ⟨0,by
    rintro _ ⟨G,rfl⟩; exact (density_between G).1⟩
  exact ⟨le_ciInf fun G => (density_between G).1,
    (ciInf_le lower (⊥ : SimpleGraph (Fin n))).trans (density_between _).2⟩

theorem collision_error_tends_zero :
    Tendsto (fun n : ℕ => 2*(1-(n.descFactorial 7:ℝ)/(n:ℝ)^7)) atTop (𝓝 0) := by
  have hne : ∀ᶠ n : ℕ in atTop, (n : ℝ)^7 ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact pow_ne_zero _ (by exact_mod_cast (show n ≠ 0 by omega))
  have hr : Tendsto (fun n : ℕ => (n.descFactorial 7 : ℝ)/(n:ℝ)^7) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hne).mp (isEquivalent_descFactorial 7)
  simpa using (tendsto_const_nhds (x := (2:ℝ))).mul ((tendsto_const_nhds (x := (1:ℝ))).sub hr)

theorem minimum_liminf_of_finite {b : ℝ} (lower : ∀ (n : ℕ), 7 ≤ n →
    ∀ G : SimpleGraph (Fin n), b ≤ density G + 2*(1-(n.descFactorial 7:ℝ)/(n:ℝ)^7)) :
    b ≤ liminf minimumDensity atTop := by
  have hb : atTop.IsBoundedUnder (· ≥ ·) minimumDensity :=
    ⟨0,show ∀ᶠ n : ℕ in atTop, 0 ≤ minimumDensity n from Eventually.of_forall fun n => (minimum_between n).1⟩
  apply (le_liminf_iff' (isCoboundedUnder_ge_of_le (f:=minimumDensity) (x:=(2:ℝ)) atTop
    (fun n => (minimum_between n).2)) hb).mpr
  intro y hy
  have herr := collision_error_tends_zero.eventually (gt_mem_nhds (sub_pos.mpr hy))
  filter_upwards [herr,eventually_ge_atTop 7] with n he hn
  apply le_ciInf
  intro G
  have h := lower n hn G
  change 2*(1-(n.descFactorial 7:ℝ)/(n:ℝ)^7) < b-y at he
  linarith

end
end C89d
