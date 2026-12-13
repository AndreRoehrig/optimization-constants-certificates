module

public import C100a.Placement
public import C100a.Axis

@[expose] public section

namespace C100a

theorem periodic_bound_of_check {c : Cert} {witness : Joint.Pair} (hc : Joint.check witness c = true)
    (hv : Radial.verify c = true) {L : ℝ} (hL : 0 < L)
    {p : Pattern} (hp : p.avoids L) : p.density ≤ cutoff := by
  have hsc : 0 < c.scale := by
    simp only [Joint.check,Bool.and_eq_true,decide_eq_true_eq] at hc
    exact hc.1.1.1.1.1
  exact density_le hc (fun P _ => ⟨p.law L P c.scale hp hsc⟩)
    (p.spectrum hL c.scale) bessel.atZero (Radial.verify_sound bessel hv)

end C100a
