/- From Andrew Barisser, QEDCore, Core.lean (general-c inequality).
Copyright (c) 2026 Andrew Barisser, MIT. See LICENSE-QEDCore.txt. -/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

namespace HeavyBallLowerBound

open Real Finset
open scoped RealInnerProductSpace

/-! ### Section 4: Sharp General-$c$ Capacity Inequality (`lem:capacity`) -/

/-- The capacity exponent $\nu(c) = \frac{\log 2}{\log(1 + \sqrt{1 + c})}$. -/
noncomputable def capacityNu (c : ℝ) : ℝ :=
  Real.log 2 / Real.log (1 + Real.sqrt (1 + c))

/-- Elementary hyperbolic bound $\sinh v > v$ for all $v > 0$. -/
private lemma lt_sinh_of_pos {v : ℝ} (hv : 0 < v) : v < Real.sinh v := by
  let g : ℝ → ℝ := fun t => Real.sinh t - t
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < deriv g t := by
    intro t ht
    have hgt : HasDerivAt g (Real.cosh t - 1) t :=
      (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
    rw [hgt.deriv]
    have hexp : Real.exp t ≠ 1 := ne_of_gt (Real.one_lt_exp_iff.mpr ht)
    have hsq : 0 < (Real.exp t - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hexp)
    have hcosh : Real.cosh t - 1 = (Real.exp t - 1) ^ 2 / (2 * Real.exp t) := by
      rw [Real.cosh_eq, Real.exp_neg]
      have hepos : Real.exp t ≠ 0 := ne_of_gt (Real.exp_pos t)
      field_simp [hepos]
      ring
    rw [hcosh]
    positivity
  have hcont : ContinuousOn g (Set.Ici 0) :=
    (Real.continuous_sinh.sub continuous_id).continuousOn
  have hmono : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont ?_
    simpa [interior_Ici] using hderiv
  have hlt := hmono (Set.self_mem_Ici) (le_of_lt hv) hv
  simpa [g] using hlt

/-- Strict monotonicity of $u \mapsto u \coth u = \frac{u \cosh u}{\sinh u}$ on $(0, \infty)$,
    proved directly via its derivative $\frac{\sinh(2u)/2 - u}{\sinh^2 u} > 0$. -/
theorem strictMonoOn_mul_coth :
    StrictMonoOn (fun u : ℝ => u * Real.cosh u / Real.sinh u) (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun u => u * Real.cosh u / Real.sinh u
  have hsinh_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < Real.sinh u := fun u hu => Real.sinh_pos_iff.mpr hu
  have hcont : ContinuousOn f (Set.Ioi 0) := by
    refine ContinuousOn.div ?_ Real.continuous_sinh.continuousOn
      (fun u hu => ne_of_gt (hsinh_pos u hu))
    exact continuousOn_id.mul Real.continuous_cosh.continuousOn
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont ?_
  intro u hu
  rw [interior_Ioi] at hu
  have hs_pos : 0 < Real.sinh u := hsinh_pos u hu
  have hs_ne : Real.sinh u ≠ 0 := ne_of_gt hs_pos
  have hnum : HasDerivAt (fun t => t * Real.cosh t) (1 * Real.cosh u + u * Real.sinh u) u :=
    (hasDerivAt_id u).mul (Real.hasDerivAt_cosh u)
  have hf : HasDerivAt f
      (((1 * Real.cosh u + u * Real.sinh u) * Real.sinh u -
        (u * Real.cosh u) * Real.cosh u) / Real.sinh u ^ 2) u :=
    hnum.div (Real.hasDerivAt_sinh u) hs_ne
  rw [hf.deriv]
  have hiden :
      (1 * Real.cosh u + u * Real.sinh u) * Real.sinh u - (u * Real.cosh u) * Real.cosh u =
        Real.sinh (2 * u) / 2 - u := by
    have hcs := Real.cosh_sq_sub_sinh_sq u
    have hs2 := Real.sinh_two_mul u
    linear_combination -u * hcs - (1 / 2 : ℝ) * hs2
  rw [hiden]
  have hu_pos : 0 < u := Set.mem_Ioi.mp hu
  have hlt : 2 * u < Real.sinh (2 * u) := lt_sinh_of_pos (by linarith : 0 < 2 * u)
  exact div_pos (by linarith) (sq_pos_of_pos hs_pos)

/-- Helper: for any $c > 0$, $0 < \nu(c) < 1$. -/
private lemma capacityNu_mem_Ioo {c : ℝ} (hc : 0 < c) :
    0 < capacityNu c ∧ capacityNu c < 1 := by
  unfold capacityNu
  have hsq_gt : 1 < Real.sqrt (1 + c) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_gt : Real.log 2 < Real.log (1 + Real.sqrt (1 + c)) :=
    Real.log_lt_log (by norm_num) (by linarith)
  exact ⟨div_pos hlog2 (lt_trans hlog2 hlog_gt), (div_lt_one (lt_trans hlog2 hlog_gt)).mpr hlog_gt⟩

/-- **Sharp General-$c$ Capacity Inequality (`lem:capacity`):**
    For every $c > 0$, setting $\nu = \frac{\log 2}{\log(1 + \sqrt{1 + c})}$, every $x, y > 0$
    satisfies
    $$\left(\frac{x + y + \sqrt{(x + y)^2 + 4 c x y}}{2}\right)^\nu \;\le\; x^\nu + y^\nu.$$ -/
theorem capacity_nu_general_c {c : ℝ} (hc : 0 < c) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ((x + y + Real.sqrt ((x + y) ^ 2 + 4 * c * x * y)) / 2) ^ capacityNu c ≤
      x ^ capacityNu c + y ^ capacityNu c := by
  set ν := capacityNu c with hν_def
  obtain ⟨hν0, hν1⟩ := capacityNu_mem_Ioo hc
  -- Step 1: Prove the normalized hyperbolic inequality w(s) ≤ 0 for all s ≥ 0.
  let z : ℝ → ℝ := fun s => Real.cosh s + Real.sqrt (Real.sinh s ^ 2 + (1 + c))
  let w : ℝ → ℝ := fun s => ν * Real.log (z s) - Real.log (2 * Real.cosh (ν * s))
  let h : ℝ → ℝ := fun s => Real.sinh s / Real.sinh (ν * s)
  have hz_pos : ∀ s : ℝ, 0 < z s := fun s => by
    dsimp only [z]
    have hc_pos : 0 < Real.cosh s := Real.cosh_pos s
    have hs_nn : 0 ≤ Real.sqrt (Real.sinh s ^ 2 + (1 + c)) := Real.sqrt_nonneg _
    linarith
  have hrad_pos : ∀ s : ℝ, 0 < Real.sinh s ^ 2 + (1 + c) := fun s => by
    nlinarith [sq_nonneg (Real.sinh s)]
  have hcosh_pos : ∀ s : ℝ, 0 < 2 * Real.cosh (ν * s) := fun s => by
    have := Real.cosh_pos (ν * s)
    linarith
  have hw0 : w 0 = 0 := by
    dsimp only [w, z]
    simp only [Real.cosh_zero, Real.sinh_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_add, mul_one]
    have hlog_ne : Real.log (1 + Real.sqrt (1 + c)) ≠ 0 := by
      have hsq_gt : 1 < Real.sqrt (1 + c) := by
        rw [Real.lt_sqrt (by norm_num)]; linarith
      exact ne_of_gt (Real.log_pos (by linarith))
    rw [hν_def, capacityNu, div_mul_cancel₀ _ hlog_ne, sub_self]
  -- Exact derivative of w(s).
  have hw_deriv : ∀ s : ℝ, HasDerivAt w
      (ν * (Real.sinh s / Real.sqrt (Real.sinh s ^ 2 + (1 + c)) -
        Real.sinh (ν * s) / Real.cosh (ν * s))) s := by
    intro s
    have hrad : HasDerivAt (fun t => Real.sinh t ^ 2 + (1 + c))
        (2 * Real.sinh s * Real.cosh s) s := by
      have h1 : HasDerivAt (fun t => Real.sinh t ^ 2) (2 * Real.sinh s ^ (2 - 1) * Real.cosh s) s :=
        (Real.hasDerivAt_sinh s).pow 2
      simpa [pow_one] using h1.add_const (1 + c)
    have hsqrt : HasDerivAt (fun t => Real.sqrt (Real.sinh t ^ 2 + (1 + c)))
        (Real.sinh s * Real.cosh s / Real.sqrt (Real.sinh s ^ 2 + (1 + c))) s := by
      have h0 := hrad.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (ne_of_gt (hrad_pos s)))
      have hfun : (fun t => Real.sqrt (Real.sinh t ^ 2 + (1 + c))) =
          (fun t => (Real.sinh t ^ 2 + (1 + c)) ^ (1 / 2 : ℝ)) := by
        funext t; exact Real.sqrt_eq_rpow _
      rw [hfun]
      convert h0 using 1
      have hr_pos : 0 < Real.sinh s ^ 2 + (1 + c) := hrad_pos s
      have hr_ne : Real.sqrt (Real.sinh s ^ 2 + (1 + c)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr_pos)
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (le_of_lt hr_pos),
        ← Real.sqrt_eq_rpow]
      field_simp [hr_ne]
    have hz_d : HasDerivAt z
        (Real.sinh s * z s / Real.sqrt (Real.sinh s ^ 2 + (1 + c))) s := by
      have h0 := (Real.hasDerivAt_cosh s).add hsqrt
      convert h0 using 1
      dsimp only [z]
      have hr_ne : Real.sqrt (Real.sinh s ^ 2 + (1 + c)) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (hrad_pos s))
      field_simp [hr_ne]
      ring
    have hlogz : HasDerivAt (fun t => ν * Real.log (z t))
        (ν * (Real.sinh s / Real.sqrt (Real.sinh s ^ 2 + (1 + c)))) s := by
      have h0 := (hz_d.log (ne_of_gt (hz_pos s))).const_mul ν
      convert h0 using 1
      have hzne : z s ≠ 0 := ne_of_gt (hz_pos s)
      field_simp [hzne]
    have hlin : HasDerivAt (fun t => ν * t) ν s := by
      simpa using (hasDerivAt_id s).const_mul ν
    have h2c : HasDerivAt (fun t => 2 * Real.cosh (ν * t))
        (2 * (Real.sinh (ν * s) * ν)) s :=
      ((Real.hasDerivAt_cosh (ν * s)).comp s hlin).const_mul 2
    have hlogc : HasDerivAt (fun t => Real.log (2 * Real.cosh (ν * t)))
        (ν * (Real.sinh (ν * s) / Real.cosh (ν * s))) s := by
      have h0 := h2c.log (ne_of_gt (hcosh_pos s))
      convert h0 using 1
      have hcne : Real.cosh (ν * s) ≠ 0 := ne_of_gt (Real.cosh_pos (ν * s))
      field_simp [hcne]
    convert hlogz.sub hlogc using 1
    ring
  have hw_cont : Continuous w :=
    continuous_iff_continuousAt.mpr (fun s => (hw_deriv s).continuousAt)
  -- Strict monotonicity of h(s) = sinh(s) / sinh(ν s) on (0, ∞).
  have hh_mono : StrictMonoOn h (Set.Ioi 0) := by
    have hcont_h : ContinuousOn h (Set.Ioi 0) := by
      refine ContinuousOn.div Real.continuous_sinh.continuousOn
        (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn ?_
      intro s hs
      exact ne_of_gt (Real.sinh_pos_iff.mpr (mul_pos hν0 hs))
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont_h ?_
    intro s hs
    rw [interior_Ioi] at hs
    have hνs_pos : 0 < ν * s := mul_pos hν0 hs
    have hνs_lt : ν * s < s := by nlinarith
    have hsh_pos : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
    have hshν_pos : 0 < Real.sinh (ν * s) := Real.sinh_pos_iff.mpr hνs_pos
    have hden_d : HasDerivAt (fun t => Real.sinh (ν * t)) (Real.cosh (ν * s) * ν) s := by
      have hlin : HasDerivAt (fun t => ν * t) ν s := by
        simpa using (hasDerivAt_id s).const_mul ν
      exact (Real.hasDerivAt_sinh (ν * s)).comp s hlin
    have hh_d : HasDerivAt h
        ((Real.cosh s * Real.sinh (ν * s) - Real.sinh s * (Real.cosh (ν * s) * ν)) /
          Real.sinh (ν * s) ^ 2) s :=
      (Real.hasDerivAt_sinh s).div hden_d (ne_of_gt hshν_pos)
    rw [hh_d.deriv]
    have hcoth : (ν * s) * Real.cosh (ν * s) / Real.sinh (ν * s) <
        s * Real.cosh s / Real.sinh s :=
      strictMonoOn_mul_coth hνs_pos hs hνs_lt
    have hnum_pos : 0 < Real.cosh s * Real.sinh (ν * s) - Real.sinh s * (Real.cosh (ν * s) * ν) := by
      have h1 : (ν * s) * Real.cosh (ν * s) * Real.sinh s <
          s * Real.cosh s * Real.sinh (ν * s) := by
        rwa [div_lt_div_iff₀ hshν_pos hsh_pos] at hcoth
      nlinarith
    exact div_pos hnum_pos (sq_pos_of_pos hshν_pos)
  -- Sign equivalence between w'(s) and h(s) - √(1 + c) for s > 0.
  have hsign_le : ∀ s > 0, h s ≤ Real.sqrt (1 + c) → deriv w s ≤ 0 := by
    intro s hs hle
    rw [(hw_deriv s).deriv]
    have hsh_pos : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
    have hshν_pos : 0 < Real.sinh (ν * s) := Real.sinh_pos_iff.mpr (mul_pos hν0 hs)
    have hchν_pos : 0 < Real.cosh (ν * s) := Real.cosh_pos (ν * s)
    have hrad_s : 0 < Real.sqrt (Real.sinh s ^ 2 + (1 + c)) := Real.sqrt_pos.mpr (hrad_pos s)
    have hsq1 : Real.sinh s ≤ Real.sqrt (1 + c) * Real.sinh (ν * s) :=
      (div_le_iff₀ hshν_pos).mp hle
    have hsq2 : Real.sinh s ^ 2 ≤ (1 + c) * Real.sinh (ν * s) ^ 2 := by
      have hmul : Real.sinh s ^ 2 ≤ (Real.sqrt (1 + c) * Real.sinh (ν * s)) ^ 2 :=
        sq_le_sq' (by nlinarith) hsq1
      rw [mul_pow, Real.sq_sqrt (by linarith)] at hmul
      exact hmul
    have hch_sq : Real.cosh (ν * s) ^ 2 = Real.sinh (ν * s) ^ 2 + 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq (ν * s)]
    have hcross_sq :
        (Real.sinh s * Real.cosh (ν * s)) ^ 2 ≤
          (Real.sinh (ν * s) * Real.sqrt (Real.sinh s ^ 2 + (1 + c))) ^ 2 := by
      rw [mul_pow, mul_pow, hch_sq, Real.sq_sqrt (le_of_lt (hrad_pos s))]
      nlinarith
    have hcross :
        Real.sinh s * Real.cosh (ν * s) ≤
          Real.sinh (ν * s) * Real.sqrt (Real.sinh s ^ 2 + (1 + c)) := by
      nlinarith [mul_pos hsh_pos hchν_pos, mul_pos hshν_pos hrad_s]
    have hfrac : Real.sinh s / Real.sqrt (Real.sinh s ^ 2 + (1 + c)) ≤
        Real.sinh (ν * s) / Real.cosh (ν * s) := by
      rwa [div_le_div_iff₀ hrad_s hchν_pos]
    nlinarith
  have hsign_ge : ∀ s > 0, Real.sqrt (1 + c) ≤ h s → 0 ≤ deriv w s := by
    intro s hs hge
    rw [(hw_deriv s).deriv]
    have hsh_pos : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
    have hshν_pos : 0 < Real.sinh (ν * s) := Real.sinh_pos_iff.mpr (mul_pos hν0 hs)
    have hchν_pos : 0 < Real.cosh (ν * s) := Real.cosh_pos (ν * s)
    have hrad_s : 0 < Real.sqrt (Real.sinh s ^ 2 + (1 + c)) := Real.sqrt_pos.mpr (hrad_pos s)
    have hsq1 : Real.sqrt (1 + c) * Real.sinh (ν * s) ≤ Real.sinh s :=
      (le_div_iff₀ hshν_pos).mp hge
    have hsq2 : (1 + c) * Real.sinh (ν * s) ^ 2 ≤ Real.sinh s ^ 2 := by
      have hmul : (Real.sqrt (1 + c) * Real.sinh (ν * s)) ^ 2 ≤ Real.sinh s ^ 2 :=
        sq_le_sq' (by nlinarith [Real.sqrt_nonneg (1 + c)]) hsq1
      rw [mul_pow, Real.sq_sqrt (by linarith)] at hmul
      exact hmul
    have hch_sq : Real.cosh (ν * s) ^ 2 = Real.sinh (ν * s) ^ 2 + 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq (ν * s)]
    have hcross_sq :
        (Real.sinh (ν * s) * Real.sqrt (Real.sinh s ^ 2 + (1 + c))) ^ 2 ≤
          (Real.sinh s * Real.cosh (ν * s)) ^ 2 := by
      rw [mul_pow, mul_pow, hch_sq, Real.sq_sqrt (le_of_lt (hrad_pos s))]
      nlinarith
    have hcross :
        Real.sinh (ν * s) * Real.sqrt (Real.sinh s ^ 2 + (1 + c)) ≤
          Real.sinh s * Real.cosh (ν * s) := by
      nlinarith [mul_pos hsh_pos hchν_pos, mul_pos hshν_pos hrad_s]
    have hfrac : Real.sinh (ν * s) / Real.cosh (ν * s) ≤
        Real.sinh s / Real.sqrt (Real.sinh s ^ 2 + (1 + c)) := by
      rwa [div_le_div_iff₀ hchν_pos hrad_s]
    nlinarith
  -- Limit w(R) → 0 as R → +∞.
  have hw_tendsto : Filter.Tendsto w Filter.atTop (nhds 0) := by
    have he2 : Filter.Tendsto (fun R : ℝ => Real.exp (-(2 * R))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) Filter.tendsto_id)
    have he2ν : Filter.Tendsto (fun R : ℝ => Real.exp (-(2 * ν * R))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2 * ν) Filter.tendsto_id)
    have hA_eq : ∀ R : ℝ, z R * Real.exp (-R) =
        (1 + Real.exp (-(2 * R))) / 2 +
          Real.sqrt (((1 - Real.exp (-(2 * R))) / 2) ^ 2 + (1 + c) * Real.exp (-(2 * R))) := by
      intro R
      dsimp only [z]
      rw [add_mul, Real.cosh_eq, Real.sinh_eq]
      have hexp_pos : 0 < Real.exp (-R) := Real.exp_pos (-R)
      have hterm1 : (Real.exp R + Real.exp (-R)) / 2 * Real.exp (-R) =
          (1 + Real.exp (-(2 * R))) / 2 := by
        rw [add_div, add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div,
          ← Real.exp_add, ← Real.exp_add]
        have h1 : R + -R = 0 := by ring
        have h2 : -R + -R = -(2 * R) := by ring
        rw [h1, h2, Real.exp_zero, ← add_div]
      have hterm2 : Real.sqrt (((Real.exp R - Real.exp (-R)) / 2) ^ 2 + (1 + c)) * Real.exp (-R) =
          Real.sqrt (((1 - Real.exp (-(2 * R))) / 2) ^ 2 + (1 + c) * Real.exp (-(2 * R))) := by
        have hsqrt_e : Real.exp (-R) = Real.sqrt (Real.exp (-R) ^ 2) :=
          (Real.sqrt_sq (le_of_lt hexp_pos)).symm
        calc
          Real.sqrt (((Real.exp R - Real.exp (-R)) / 2) ^ 2 + (1 + c)) * Real.exp (-R)
            = Real.sqrt (((Real.exp R - Real.exp (-R)) / 2) ^ 2 + (1 + c)) *
                Real.sqrt (Real.exp (-R) ^ 2) := by rw [← hsqrt_e]
          _ = Real.sqrt ((((Real.exp R - Real.exp (-R)) / 2) ^ 2 + (1 + c)) * Real.exp (-R) ^ 2) := by
              rw [← Real.sqrt_mul (by positivity)]
          _ = Real.sqrt (((1 - Real.exp (-(2 * R))) / 2) ^ 2 + (1 + c) * Real.exp (-(2 * R))) := by
              congr 1
              have hs : (Real.exp R - Real.exp (-R)) / 2 * Real.exp (-R) =
                  (1 - Real.exp (-(2 * R))) / 2 := by
                rw [sub_div, sub_mul, div_mul_eq_mul_div, div_mul_eq_mul_div,
                  ← Real.exp_add, ← Real.exp_add]
                have h1 : R + -R = 0 := by ring
                have h2 : -R + -R = -(2 * R) := by ring
                rw [h1, h2, Real.exp_zero, ← sub_div]
              have he2_eq : Real.exp (-R) ^ 2 = Real.exp (-(2 * R)) := by
                rw [sq, ← Real.exp_add]; congr 1; ring
              calc
                (((Real.exp R - Real.exp (-R)) / 2) ^ 2 + (1 + c)) * Real.exp (-R) ^ 2
                  = ((Real.exp R - Real.exp (-R)) / 2 * Real.exp (-R)) ^ 2 +
                      (1 + c) * Real.exp (-R) ^ 2 := by ring
                _ = ((1 - Real.exp (-(2 * R))) / 2) ^ 2 + (1 + c) * Real.exp (-(2 * R)) := by
                    rw [hs, he2_eq]
      rw [hterm1, hterm2]
    have hB_eq : ∀ R : ℝ, 2 * Real.cosh (ν * R) * Real.exp (-(ν * R)) =
        1 + Real.exp (-(2 * ν * R)) := by
      intro R
      rw [Real.cosh_eq]
      have h1 : ν * R + -(ν * R) = 0 := by ring
      have h2 : -(ν * R) + -(ν * R) = -(2 * ν * R) := by ring
      calc
        2 * ((Real.exp (ν * R) + Real.exp (-(ν * R))) / 2) * Real.exp (-(ν * R))
          = Real.exp (ν * R) * Real.exp (-(ν * R)) + Real.exp (-(ν * R)) * Real.exp (-(ν * R)) := by
            ring
        _ = Real.exp (ν * R + -(ν * R)) + Real.exp (-(ν * R) + -(ν * R)) := by
            rw [← Real.exp_add, ← Real.exp_add]
        _ = 1 + Real.exp (-(2 * ν * R)) := by rw [h1, h2, Real.exp_zero]
    have hw_rewrite : ∀ R : ℝ, w R =
        ν * Real.log (z R * Real.exp (-R)) -
          Real.log (2 * Real.cosh (ν * R) * Real.exp (-(ν * R))) := by
      intro R
      dsimp only [w]
      rw [Real.log_mul (ne_of_gt (hz_pos R)) (ne_of_gt (Real.exp_pos (-R))),
        Real.log_mul (ne_of_gt (hcosh_pos R)) (ne_of_gt (Real.exp_pos (-(ν * R)))),
        Real.log_exp, Real.log_exp]
      ring
    have hA_lim : Filter.Tendsto (fun R : ℝ => z R * Real.exp (-R)) Filter.atTop (nhds 1) := by
      simp_rw [hA_eq]
      have ht1 : Filter.Tendsto (fun R : ℝ => (1 + Real.exp (-(2 * R))) / 2)
          Filter.atTop (nhds ((1 + 0) / 2)) :=
        (tendsto_const_nhds.add he2).div_const 2
      have ht2 : Filter.Tendsto
          (fun R : ℝ => Real.sqrt (((1 - Real.exp (-(2 * R))) / 2) ^ 2 +
            (1 + c) * Real.exp (-(2 * R))))
          Filter.atTop (nhds (Real.sqrt (((1 - 0) / 2) ^ 2 + (1 + c) * 0))) := by
        refine Filter.Tendsto.sqrt ?_
        exact (((tendsto_const_nhds.sub he2).div_const 2).pow 2).add (he2.const_mul (1 + c))
      convert ht1.add ht2 using 1
      rw [show ((1 - (0 : ℝ)) / 2) ^ 2 + (1 + c) * 0 = (1 / 2) ^ 2 by ring,
        Real.sqrt_sq (by norm_num)]
      norm_num
    have hB_lim : Filter.Tendsto
        (fun R : ℝ => 2 * Real.cosh (ν * R) * Real.exp (-(ν * R))) Filter.atTop (nhds 1) := by
      simp_rw [hB_eq]
      simpa using tendsto_const_nhds.add he2ν
    have hlogA : Filter.Tendsto (fun R : ℝ => ν * Real.log (z R * Real.exp (-R)))
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun R : ℝ => Real.log (z R * Real.exp (-R)))
          Filter.atTop (nhds (Real.log 1)) :=
        (Real.continuousAt_log (by norm_num)).tendsto.comp hA_lim
      simpa [Real.log_one] using h0.const_mul ν
    have hlogB : Filter.Tendsto
        (fun R : ℝ => Real.log (2 * Real.cosh (ν * R) * Real.exp (-(ν * R))))
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto
          (fun R : ℝ => Real.log (2 * Real.cosh (ν * R) * Real.exp (-(ν * R))))
          Filter.atTop (nhds (Real.log 1)) :=
        (Real.continuousAt_log (by norm_num)).tendsto.comp hB_lim
      simpa [Real.log_one] using h0
    have hsub : Filter.Tendsto
        (fun R : ℝ => ν * Real.log (z R * Real.exp (-R)) -
          Real.log (2 * Real.cosh (ν * R) * Real.exp (-(ν * R))))
        Filter.atTop (nhds 0) := by
      simpa using hlogA.sub hlogB
    exact hsub.congr (fun R => (hw_rewrite R).symm)
  -- Core deduction: w(s) ≤ 0 for all s ≥ 0 by splitting on h(s) ≤ √(1+c) vs h(s) > √(1+c).
  have hw_nonpos : ∀ s : ℝ, 0 ≤ s → w s ≤ 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rw [hw0]
    · rcases le_or_gt (h s) (Real.sqrt (1 + c)) with hle | hgt
      · -- On (0, s), h(u) < h(s) ≤ √(1 + c), so w'(u) ≤ 0, hence w(s) ≤ w(0) = 0.
        have hanti : AntitoneOn w (Set.Icc 0 s) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc 0 s) hw_cont.continuousOn
            (fun u _ => (hw_deriv u).differentiableAt.differentiableWithinAt) ?_
          intro u hu
          rw [interior_Icc] at hu
          exact hsign_le u hu.1 (le_trans (le_of_lt (hh_mono hu.1 hs_pos hu.2)) hle)
        calc
          w s ≤ w 0 := hanti (Set.left_mem_Icc.mpr (le_of_lt hs_pos))
            (Set.right_mem_Icc.mpr (le_of_lt hs_pos)) (le_of_lt hs_pos)
          _ = 0 := hw0
      · -- On (s, ∞), h(u) > h(s) > √(1 + c), so w'(u) ≥ 0, hence w(s) ≤ lim_{R→∞} w(R) = 0.
        have hmono : MonotoneOn w (Set.Ici s) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici s) hw_cont.continuousOn
            (fun u _ => (hw_deriv u).differentiableAt.differentiableWithinAt) ?_
          intro u hu
          rw [interior_Ici] at hu
          exact hsign_ge u (lt_trans hs_pos hu)
            (le_of_lt (lt_trans hgt (hh_mono hs_pos (lt_trans hs_pos hu) hu)))
        exact ge_of_tendsto hw_tendsto
          (Filter.eventually_atTop.mpr ⟨s, fun R hR => hmono Set.self_mem_Ici hR hR⟩)
  -- Step 2: Reduce general x, y > 0 to s = |log(x/y)| / 2 ≥ 0.
  have hmain_ordered : ∀ a b : ℝ, 0 < a → 0 < b → b ≤ a →
      ((a + b + Real.sqrt ((a + b) ^ 2 + 4 * c * a * b)) / 2) ^ ν ≤ a ^ ν + b ^ ν := by
    intro a b ha hb hba
    set g := Real.sqrt (a * b)
    set s := Real.log (a / b) / 2
    have hg_pos : 0 < g := Real.sqrt_pos.mpr (mul_pos ha hb)
    have hs_nn : 0 ≤ s := by
      dsimp only [s]
      have h1 : 1 ≤ a / b := (one_le_div hb).mpr hba
      linarith [Real.log_nonneg h1]
    have hes : Real.exp s = Real.sqrt (a / b) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos ha hb)]
      congr 1; dsimp only [s]; ring
    have hems : Real.exp (-s) = Real.sqrt (b / a) := by
      rw [Real.exp_neg, hes, ← Real.sqrt_inv, inv_div]
    have ha_eq : a = g * Real.exp s := by
      rw [hes]
      dsimp only [g]
      rw [← Real.sqrt_mul (le_of_lt (mul_pos ha hb)),
        show a * b * (a / b) = a * a by field_simp [ne_of_gt hb], Real.sqrt_mul_self (le_of_lt ha)]
    have hb_eq : b = g * Real.exp (-s) := by
      rw [hems]
      dsimp only [g]
      rw [← Real.sqrt_mul (le_of_lt (mul_pos ha hb)),
        show a * b * (b / a) = b * b by field_simp [ne_of_gt ha], Real.sqrt_mul_self (le_of_lt hb)]
    have hsum_eq : a + b = 2 * g * Real.cosh s := by
      rw [ha_eq, hb_eq, Real.cosh_eq]; ring
    have hprod_eq : a * b = g ^ 2 := (Real.sq_sqrt (le_of_lt (mul_pos ha hb))).symm
    have hlhs_eq : (a + b + Real.sqrt ((a + b) ^ 2 + 4 * c * a * b)) / 2 = g * z s := by
      rw [show 4 * c * a * b = 4 * c * (a * b) by ring, hsum_eq, hprod_eq]
      have hrad_eq : (2 * g * Real.cosh s) ^ 2 + 4 * c * g ^ 2 =
          (2 * g) ^ 2 * (Real.sinh s ^ 2 + (1 + c)) := by
        have hcs := Real.cosh_sq_sub_sinh_sq s
        nlinarith [hcs]
      rw [hrad_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
      dsimp only [z]
      ring
    have hrhs_eq : a ^ ν + b ^ ν = g ^ ν * (2 * Real.cosh (ν * s)) := by
      rw [ha_eq, hb_eq, Real.mul_rpow (le_of_lt hg_pos) (le_of_lt (Real.exp_pos s)),
        Real.mul_rpow (le_of_lt hg_pos) (le_of_lt (Real.exp_pos (-s))),
        ← Real.exp_mul, ← Real.exp_mul, Real.cosh_eq]
      have hm1 : s * ν = ν * s := mul_comm s ν
      have hm2 : -s * ν = -(ν * s) := by ring
      rw [hm1, hm2]
      ring
    have hz_rpow : z s ^ ν ≤ 2 * Real.cosh (ν * s) := by
      have hw_le := hw_nonpos s hs_nn
      dsimp only [w] at hw_le
      have h1 : Real.log (z s) * ν ≤ Real.log (2 * Real.cosh (ν * s)) := by linarith
      calc
        z s ^ ν = Real.exp (Real.log (z s) * ν) := Real.rpow_def_of_pos (hz_pos s) ν
        _ ≤ Real.exp (Real.log (2 * Real.cosh (ν * s))) := Real.exp_le_exp.mpr h1
        _ = 2 * Real.cosh (ν * s) := Real.exp_log (hcosh_pos s)
    rw [hlhs_eq, hrhs_eq, Real.mul_rpow (le_of_lt hg_pos) (le_of_lt (hz_pos s))]
    exact mul_le_mul_of_nonneg_left hz_rpow (le_of_lt (Real.rpow_pos_of_pos hg_pos ν))
  rcases le_total y x with hyx | hxy
  · exact hmain_ordered x y hx hy hyx
  · have hsym := hmain_ordered y x hy hx hxy
    have h1 : x + y = y + x := add_comm x y
    have h2 : 4 * c * x * y = 4 * c * y * x := by ring
    have h3 : x ^ ν + y ^ ν = y ^ ν + x ^ ν := add_comm _ _
    rw [h1, h2, h3]
    exact hsym
end HeavyBallLowerBound
