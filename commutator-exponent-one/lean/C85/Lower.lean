module

public import C85.Template
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Exponential

/-! Popa's quantitative lower bound, via the expansion of [D^j,X]. -/
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace C85
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A]

local notation "br" => Optim.Commutators.commutator

omit [NormedAlgebra ℂ A] in
theorem err_pow (D X : A) (hd : ‖D‖ ≤ 1) {ε : ℝ} (he : ‖br D X - 1‖ ≤ ε)
    (m : ℕ) : ‖br (D^(m+1)) X - (m+1) • D^m‖ ≤ (m+1:ℝ) * ε := by
  have hp (i : ℕ) : ‖D^i‖ ≤ 1 := (norm_pow_le ..).trans
    ((pow_le_pow_left₀ (norm_nonneg _) hd _).trans (by simp))
  induction m with
  | zero => simpa
  | succ m ih =>
    have h : br (D^(m+1+1)) X - (m+1+1) • D^(m+1) =
        (br (D^(m+1)) X - (m+1) • D^m)*D + D^(m+1)*(br D X - 1) := by
      rw [add_smul (m+1),one_smul,sub_mul,smul_mul_assoc,← pow_succ]
      simp only [Optim.Commutators.commutator,pow_succ]
      noncomm_ring
    rw [h]
    refine (norm_add_le ..).trans ?_
    refine (add_le_add ((norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) hd))
      ((norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (hp _)))).trans ?_
    push_cast; linarith

theorem popa_unit (D X : A) (hd : ‖D‖ ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (he : ‖br D X - 1‖ ≤ ε) : 1 ≤ ε * Real.exp (2*‖X‖) := by
  let x := 2*‖X‖
  have hx : 0 ≤ x := by unfold x; positivity
  let a (j : ℕ) := x^j / j.factorial
  have ha (j : ℕ) : 0 ≤ a j := by unfold a; positivity
  have step (j : ℕ) :
      a j * ‖D^j‖ ≤ ε * a j + a (j+1) * ‖D^(j+1)‖ := by
    have hb := err_pow D X hd he j
    have hh : ((j:ℝ)+1) * ‖D^j‖ ≤ ((j:ℝ)+1)*ε + x*‖D^(j+1)‖ := by
      have h0 := norm_sub_le (br (D^(j+1)) X) (br (D^(j+1)) X - (j+1) • D^j)
      rw [sub_sub_cancel,← Nat.cast_smul_eq_nsmul ℂ,norm_smul,Complex.norm_natCast,Nat.cast_add,Nat.cast_one] at h0
      have hc := (norm_sub_le (D^(j+1)*X) (X*D^(j+1))).trans
        (add_le_add (norm_mul_le ..) (norm_mul_le ..))
      unfold Optim.Commutators.commutator at h0 hb
      rw [← Nat.cast_smul_eq_nsmul ℂ] at hb
      unfold x
      linarith
    have eq : a (j+1) * ((j:ℝ)+1) = a j*x := by
      simp only [a,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      field_simp
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (j:ℝ)+1)
    nlinarith only [mul_le_mul_of_nonneg_left hh (ha j),
      congrArg (· * ‖D^(j+1)‖) eq]
  have partials (m : ℕ) :
      1 ≤ ε * (∑ i ∈ range m, a i) + a m * ‖D^m‖ := by
    induction m with
    | zero => simp [a]
    | succ m ih =>
      rw [sum_range_succ]; linarith [step m]
  have h (m : ℕ) : 1 ≤ ε * Real.exp x + a m := by
    refine (partials m).trans (add_le_add (mul_le_mul_of_nonneg_left
      (Real.sum_le_exp_of_nonneg hx m) hε.le) (mul_le_of_le_one_right (ha m) ?_))
    exact (norm_pow_le ..).trans ((pow_le_pow_left₀ (norm_nonneg _) hd _).trans (by simp))
  have hal : Tendsto a atTop (𝓝 0) := (Real.summable_pow_div_factorial x).tendsto_atTop_zero
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := ε * Real.exp x)).add hal :
      Tendsto (fun m => ε * Real.exp x + a m) atTop (𝓝 (ε * Real.exp x))) (Eventually.of_forall h)

theorem popa (D X : A) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (he : ‖br D X - 1‖ ≤ ε) : Real.log (1/ε) / 2 ≤ ‖D‖*‖X‖ := by
  have hn : D ≠ 0 := by
    rintro rfl
    simp [Optim.Commutators.commutator] at he
    linarith
  have hd := norm_pos_iff.mpr hn
  let c : ℂ := ‖D‖
  have hc : ‖c‖ = ‖D‖ := by simp [c]
  have hc' : c ≠ 0 := norm_pos_iff.mp (hc.symm ▸ hd)
  have hu : ‖c⁻¹ • D‖ ≤ 1 := by rw [norm_smul,norm_inv,hc,inv_mul_cancel₀ hd.ne']
  have hb : br (c⁻¹ • D) (c • X) = br D X := by
    simp only [Optim.Commutators.commutator,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,
      smul_smul,mul_inv_cancel₀ hc',inv_mul_cancel₀ hc',one_smul]
  have hw := popa_unit (c⁻¹ • D) (c • X) hu hε (by rwa [hb])
  rw [norm_smul,hc] at hw
  have h1 : 1/ε ≤ Real.exp (2*(‖D‖*‖X‖)) := (div_le_iff₀' hε).mpr hw
  have h := Real.log_le_log (by positivity) h1
  rw [Real.log_exp] at h
  linarith
end C85
