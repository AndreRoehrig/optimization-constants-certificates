import Mathlib

/-! The squarefree Pólya–Vinogradov constant, including the lower bound for
the infimum over *all* real coefficients. -/

set_option autoImplicit false
noncomputable section
open Finset

namespace C72a

inductive Parity | even | odd

def Parity.accepts {q : ℕ} (p : Parity) (χ : DirichletCharacter ℂ q) : Prop :=
  match p with
  | .even => χ.Even
  | .odd => χ.Odd

/-- The endpoint zero can be included since its sum is zero. -/
def initialMaximum {q : ℕ} (χ : DirichletCharacter ℂ q) : ℝ :=
  (range (q + 1)).sup' (by simp) (fun N => ‖∑ n ∈ Ioc 0 N, (χ n : ℂ)‖)

theorem initialMaximum_le_iff {q : ℕ} (χ : DirichletCharacter ℂ q) (b : ℝ) :
    initialMaximum χ ≤ b ↔ ∀ N ≤ q, ‖∑ n ∈ Ioc 0 N, (χ n : ℂ)‖ ≤ b := by
  simp [initialMaximum, sup'_le_iff]

theorem initialMaximum_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q) :
    0 ≤ initialMaximum χ := by
  have h := (initialMaximum_le_iff χ _).mp le_rfl 0 (Nat.zero_le q)
  simpa using h

/-- The epsilon definition of the uniform asymptotic coefficient, over real numbers. -/
def admissible (p : Parity) : Set ℝ := {c | ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ,
  ∀ q ≥ Q, Squarefree q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    p.accepts χ → initialMaximum χ ≤ (c + ε) * Real.sqrt q * Real.log q}

def parityConstant (p : Parity) : ℝ := sInf (admissible p)
def constant : ℝ := max (parityConstant .even) (parityConstant .odd)

def logLogEstimate (C : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → 3 ≤ q →
    ∀ T : ℕ, ‖∑ n ∈ Ioc 0 T, (χ n : ℂ)‖ ≤ C * Real.sqrt q * Real.log (Real.log q)

/-- A concrete sufficient conductor threshold for a given positive error. -/
def threshold (C ε : ℝ) : ℕ := max 3 ⌈Real.exp ((2 * C / ε) ^ 2)⌉₊

theorem uniform_upper {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hPV : logLogEstimate C)
    {q : ℕ} (hq : threshold C ε ≤ q) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    initialMaximum χ ≤ ε * Real.sqrt q * Real.log q := by
  have h3 : 3 ≤ q := (le_max_left _ _).trans hq
  let : NeZero q := ⟨by omega⟩
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hL : 0 < Real.log q := Real.log_pos hq1
  have hexp : Real.exp ((2 * C / ε) ^ 2) ≤ (q : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hq)
  have hsq := Real.sqrt_le_sqrt ((Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < q)).2 hexp)
  rw [Real.sqrt_sq (by positivity : 0 ≤ 2 * C / ε)] at hsq
  have hcoef := (div_le_iff₀ hε).mp hsq
  have hsmall := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hL)
  rw [Real.log_sqrt hL.le] at hsmall
  have hratio : C * Real.log (Real.log q) ≤ ε * Real.log q := calc
    _ ≤ C * (2 * Real.sqrt (Real.log q)) := by gcongr; linarith
    _ = (2 * C) * Real.sqrt (Real.log q) := by ring
    _ ≤ (Real.sqrt (Real.log q) * ε) * Real.sqrt (Real.log q) :=
      mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)
    _ = ε * (Real.sqrt (Real.log q)) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt hL.le]
  apply (initialMaximum_le_iff χ _).2
  intro N _
  calc
    _ ≤ C * Real.sqrt q * Real.log (Real.log q) := hPV q χ hχ h3 N
    _ = (C * Real.log (Real.log q)) * Real.sqrt q := by ring
    _ ≤ (ε * Real.log q) * Real.sqrt q := mul_le_mul_of_nonneg_right hratio (Real.sqrt_nonneg _)
    _ = _ := by ring

private def residue : Parity → ℕ | .even => 1 | .odd => 3

/-- Primitive characters of either parity occur at arbitrarily large prime conductors. -/
theorem parity_witness (p : Parity) (B : ℕ) :
    ∃ q ≥ B, 3 ≤ q ∧ Squarefree q ∧ ∃ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive ∧ p.accepts χ := by
  classical
  have hcop : (residue p).Coprime 4 := by cases p <;> decide
  obtain ⟨q, hB, hprime, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max B 3) (q := 4) (by decide) hcop
  have h3 : 3 ≤ q := by omega
  let : Fact q.Prime := ⟨hprime⟩
  have hchar : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  let χ : DirichletCharacter ℂ q := (quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)
  have hne : χ ≠ 1 := by
    obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' hchar
    intro heq
    have he := congrArg (fun ψ : DirichletCharacter ℂ q => ψ (u : ZMod q)) heq
    simp [χ, MulChar.ringHomComp_apply, hu] at he
    norm_num at he
  have hprim : χ.IsPrimitive :=
    (hprime.eq_one_or_self_of_dvd _ χ.conductor_dvd_level).resolve_left
      (fun h => hne (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h))
  refine ⟨q, by omega, h3, hprime.squarefree, χ, hprim, ?_⟩
  have hval : χ (-1) = (if q % 2 = 0 then 0 else if q % 4 = 1 then 1 else -1) := by
    change (Int.castRingHom ℂ) (quadraticChar (ZMod q) (-1)) = _
    rw [quadraticChar_neg_one hchar, ZMod.card, ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> norm_num
  cases p with
  | even =>
    change χ (-1) = 1
    have hm : q % 4 = 1 := hmod
    rw [hval]
    simp [hm, show q % 2 ≠ 0 by omega]
  | odd =>
    change χ (-1) = -1
    have hm : q % 4 = 3 := hmod
    rw [hval]
    simp [hm, show q % 2 ≠ 0 by omega]

theorem zero_isLeast (p : Parity) {C : ℝ} (hC : 0 < C) (hPV : logLogEstimate C) :
    IsLeast (admissible p) 0 := by
  constructor
  · intro ε hε
    refine ⟨threshold C ε, fun q hq _ χ hχ _ => ?_⟩
    simpa using uniform_upper hC hε hPV hq χ hχ
  · intro c hc
    by_contra! hneg
    obtain ⟨Q, hQ⟩ := hc (-c / 2) (by linarith)
    obtain ⟨q, hq, h3, hs, χ, hχ, hp⟩ := parity_witness p Q
    have h := hQ q hq hs χ hχ hp
    have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
    have hstrict : (c + -c / 2) * Real.sqrt q * Real.log q < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (Real.sqrt_pos.2 (by linarith)))
        (Real.log_pos hq1)
    exact (not_lt_of_ge (initialMaximum_nonneg χ)) (h.trans_lt hstrict)

/-- Transfer a uniform primitive-character bound to the two catalogue infima. -/
theorem exact_value_of_estimate (h : ∃ C : ℝ, 0 < C ∧ logLogEstimate C) :
    parityConstant .even = 0 ∧ parityConstant .odd = 0 ∧ constant = 0 := by
  obtain ⟨C, hC, hPV⟩ := h
  have hpar (p : Parity) : parityConstant p = 0 := (zero_isLeast p hC hPV).csInf_eq
  exact ⟨hpar .even, hpar .odd, by simp [constant, hpar]⟩

end C72a
