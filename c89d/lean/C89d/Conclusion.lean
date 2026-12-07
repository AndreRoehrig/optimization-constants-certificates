import C89d.Soundness
import C89d.SevenSets
import C89d.GramData
import C89d.OrderedProof

namespace C89d
open scoped BigOperators Topology
open Filter
noncomputable section

/-- Pinho's actual six-clique inequality for every symmetric Boolean
colouring with arbitrary nonnegative weights. -/
theorem six_clique_certificate {V : Type*} [Fintype V] (c : V → V → Bool)
    (hs : ∀ i j, c i j = c j i) (w : V → ℝ) (hw : Nonneg w) :
    (8280981029 / 250000000000000 : ℝ) * mass w^6 ≤
      clique (Flag.colour c) 6 w + clique (opposite (Flag.colour c)) 6 w :=
  Flag.six_from_flags Pinho.valid_factors Pinho.ordered_slacks c hs w hw

/-- The unrestricted weighted inequality for five- and seven-cliques, in both possible colour conventions. -/
theorem weighted_clique_certificate {V : Type*} [Fintype V] (c : V → V → Bool)
    (hs : ∀ i j, c i j = c j i) : Weighted57 (Flag.colour c) := by
  have h := Flag.weighted_from_flags Weighted.valid_factors Weighted.ordered_slacks
    (Flag.neg c) (Flag.neg_symm hs)
  have hneg : Flag.neg (Flag.neg c) = c := by funext i j; simp [Flag.neg]
  rw [hneg] at h; exact h

def adjacency {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n) : Bool := by
  classical exact decide (G.Adj x y)

theorem adjacency_symm {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ i j, adjacency G i j = adjacency G j i := by
  classical intro i j; simp only [adjacency, G.adj_comm i j]

theorem colour_adjacency {n : ℕ} (G : SimpleGraph (Fin n)) : Flag.colour (adjacency G) = red G := by
  classical funext i j; simp [Flag.colour,adjacency,red]

theorem inputs_for_graph {n : ℕ} (G : SimpleGraph (Fin n)) :
    Weighted57 (red G) ∧ Weighted57 (opposite (red G)) ∧ Pinho66 (red G) := by
  let c := adjacency G
  have h := adjacency_symm G
  rw [← colour_adjacency G, ← Flag.colour_neg]
  exact ⟨weighted_clique_certificate c h,weighted_clique_certificate (Flag.neg c) (Flag.neg_symm h),
    six_clique_certificate c h⟩

/-- Uniform finite conclusion for the proportion of monochromatic injective seven-tuples. -/
theorem seven_clique_finite {n : ℕ} (hn : 7 ≤ n) (G : SimpleGraph (Fin n)) :
    (42389 / 25000000000000 : ℝ) ≤ density G + 2*(1-(n.descFactorial 7:ℝ)/(n:ℝ)^7) := by
  obtain ⟨a,b,c⟩ := inputs_for_graph G
  exact finite_comparison hn G a b c

/-- A closed lower bound on the limiting minimum over *all* finite graphs.
Using the lower limit makes this independent of any convergence assumption. -/
theorem injective_record : (42389 / 25000000000000 : ℝ) ≤ liminf minimumDensity atTop :=
  minimum_liminf_of_finite (fun _ hn G => seven_clique_finite hn G)

/-- Minimum number of monochromatic seven-element sets divided by the
number of all seven-element sets, over every two-colouring of the edges. -/
def minimumSetDensity (n : ℕ) : ℝ :=
  ⨅ G : SimpleGraph (Fin n), (SetCount.count (adjacency G) : ℝ) / n.choose 7

/-- The catalogue lower bound with precisely its seven-set normalization.
The lower limit formulation also covers a minimum sequence without an
assumption that it converges. -/
theorem catalogue_record : (42389 / 25000000000000 : ℝ) ≤ liminf minimumSetDensity atTop := by
  have he : minimumDensity =ᶠ[atTop] minimumSetDensity := by
    filter_upwards [eventually_ge_atTop 7] with n hn
    apply congrArg iInf
    funext G
    exact SetCount.count_density hn G (adjacency G) (adjacency_symm G) (colour_adjacency G)
  rw [← liminf_congr he]
  exact injective_record

theorem catalogue_limit_record {C : ℝ} (h : Tendsto minimumSetDensity atTop (𝓝 C)) :
    42389 / 25000000000000 ≤ C := by
  simpa only [h.liminf_eq] using catalogue_record

/-- Every sequence of finite two-colourings whose seven-clique density has a limit satisfies
the proposed C89d bound. In particular this applies to minimizing colourings at every size. -/
theorem seven_clique_limit (G : (n : ℕ) → SimpleGraph (Fin n)) {C : ℝ}
    (h : Tendsto (fun n => density (G n)) atTop (𝓝 C)) : 42389 / 25000000000000 ≤ C :=
  catalogue_limit G h (fun n => (inputs_for_graph (G n)).1)
    (fun n => (inputs_for_graph (G n)).2.1) (fun n => (inputs_for_graph (G n)).2.2)

end
end C89d
