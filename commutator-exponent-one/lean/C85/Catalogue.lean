module

public import C85.Limit

/- The conclusion expanded independently of the catalogue abbreviations. -/
@[expose] public section
open Filter Topology
theorem C85.catalogue_equality (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (hH : ¬ Module.Finite ℂ H) :
    limsup (fun ε : ℝ =>
      Real.log (sInf {r : ℝ | ∃ D X : H →L[ℂ] H,
        ‖D * X - X * D - 1‖ ≤ ε ∧ r = ‖D‖ * ‖X‖}) /
        Real.log (Real.log (1 / ε))) (𝓝[>] 0) = 1 :=
  C85.exact_exponent hH
