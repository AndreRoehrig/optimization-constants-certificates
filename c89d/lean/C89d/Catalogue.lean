import C89d.Sampling
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.CardEmbedding

namespace C89d
open scoped BigOperators Topology
open Filter
noncomputable section

/-- The red indicator of an ordinary finite simple graph. On distinct
vertices its opposite is the blue edge indicator. -/
def red {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : ℝ := by
  classical exact if G.Adj i j then 1 else 0

theorem red_colour {n : ℕ} (G : SimpleGraph (Fin n)) : Colour (red G) := by
  classical
  constructor
  · intro x y; unfold red; split <;> norm_num
  · intro x y; unfold red; split <;> norm_num
  · intro x y; simp only [red, G.adj_comm x y]

def mono {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin 7 → Fin n) : ℝ :=
  cliqueKernel (red G) 7 v + cliqueKernel (opposite (red G)) 7 v

abbrev InjectiveTuples (n : ℕ) := {v : Fin 7 → Fin n // Function.Injective v}

/-- Mean over the ordered injective seven-tuples. Each seven-set has precisely
7! orders, so this is the density in the catalogue. -/
def density {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ := by
  classical exact (∑ v : InjectiveTuples n, mono G v.val) / n.descFactorial 7

theorem card_injectiveTuples (n : ℕ) : Fintype.card (InjectiveTuples n) = n.descFactorial 7 := by
  let e : InjectiveTuples n ≃ (Fin 7 ↪ Fin n) :=
    ⟨fun v => ⟨v.1,v.2⟩, fun f => ⟨f,f.injective⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

theorem finite_comparison {n : ℕ} (hn : 7 ≤ n) (G : SimpleGraph (Fin n))
    (h57 : Weighted57 (red G)) (h75 : Weighted57 (opposite (red G))) (h66 : Pinho66 (red G)) :
    record ≤ density G + 2*(1 - (n.descFactorial 7 : ℝ)/(n:ℝ)^7) := by
  classical
  let I := Function.Injective (α := Fin 7) (β := Fin n)
  have hc := red_colour G
  have h₀ (v : Fin 7 → Fin n) : 0 ≤ mono G v :=
    add_nonneg (kernel_between hc 7 v).1 (kernel_between hc.flip 7 v).1
  have h₂ (v : Fin 7 → Fin n) : mono G v ≤ 2 := by
    unfold mono; linarith [(kernel_between hc 7 v).2, (kernel_between hc.flip 7 v).2]
  have hcBad : Fintype.card {v : Fin 7 → Fin n // ¬ I v} = n^7 - n.descFactorial 7 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [show Fintype.card {v : Fin 7 → Fin n // I v} = n.descFactorial 7 from card_injectiveTuples n]
  have hdn : 0 < (n.descFactorial 7 : ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hn
  have hN : 0 < (n:ℝ)^7 := by
    have hn' : 0 < n := by omega
    positivity
  have hle := Nat.descFactorial_le_pow n 7
  have hleR : (n.descFactorial 7 : ℝ) ≤ (n : ℝ)^7 := by exact_mod_cast hle
  have hbad : (∑ v : {v : Fin 7 → Fin n // ¬ I v}, mono G v.val) ≤
      2*((n:ℝ)^7 - n.descFactorial 7) := by
    calc
      _ ≤ ∑ _ : {v : Fin 7 → Fin n // ¬ I v}, (2 : ℝ) :=
        Finset.sum_le_sum fun v _ => h₂ v.val
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcBad, Nat.cast_sub hle, Nat.cast_pow]
        ring
  have hnum : (∑ v : InjectiveTuples n, mono G v.val) = density G * n.descFactorial 7 := by
    unfold density; field_simp
  have hden : 0 ≤ density G := div_nonneg (Finset.sum_nonneg fun v _ => h₀ v.val) hdn.le
  have htotal : record * (n:ℝ)^7 ≤ ∑ v, mono G v := by
    have h := seven_of_certificates hc h57 h75 h66 (fun _ => 1) (fun _ => zero_le_one)
    simpa [mass, ← sample_clique, sample, weight, mono, Finset.sum_add_distrib] using h
  have hs : (∑ v, mono G v) =
      (∑ v : InjectiveTuples n, mono G v.val) + ∑ v : {v : Fin 7 → Fin n // ¬ I v}, mono G v.val :=
    (Fintype.sum_subtype_add_sum_subtype I (mono G)).symm
  rw [hs, hnum] at htotal
  have h' := mul_le_mul_of_nonneg_left hleR hden
  apply (mul_le_mul_iff_left₀ hN).mp
  field_simp
  linarith

/-- Every convergent sequence of graph densities, in particular a sequence
of minimizing colourings, obeys the bound under the two flag inequalities. -/
theorem catalogue_limit (G : (n : ℕ) → SimpleGraph (Fin n)) {C : ℝ}
    (hlim : Tendsto (fun n => density (G n)) atTop (𝓝 C))
    (h57 : ∀ n, Weighted57 (red (G n))) (h75 : ∀ n, Weighted57 (opposite (red (G n))))
    (h66 : ∀ n, Pinho66 (red (G n))) : 42389 / 25000000000000 ≤ C := by
  have hne : ∀ᶠ n : ℕ in atTop, (n : ℝ)^7 ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact pow_ne_zero _ (by exact_mod_cast (show n ≠ 0 by omega))
  have hratio : Tendsto (fun n : ℕ => (n.descFactorial 7 : ℝ)/(n:ℝ)^7) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hne).mp (isEquivalent_descFactorial 7)
  have herr := (tendsto_const_nhds (x := (2:ℝ))).mul
    ((tendsto_const_nhds (x := (1:ℝ))).sub hratio)
  have hfull := hlim.add herr
  have hfinally : ∀ᶠ n in atTop, record ≤ density (G n) + 2*(1-(n.descFactorial 7:ℝ)/(n:ℝ)^7) := by
    filter_upwards [eventually_ge_atTop 7] with n hn
    exact finite_comparison hn (G n) (h57 n) (h75 n) (h66 n)
  simpa [record] using ge_of_tendsto hfull hfinally

end
end C89d
