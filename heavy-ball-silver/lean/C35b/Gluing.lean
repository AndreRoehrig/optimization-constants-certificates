/- Adapted from Andrew Barisser, QEDCore, RecursiveGluing.lean (silver part).
Copyright (c) 2026 Andrew Barisser, MIT. See LICENSE-QEDCore.txt. -/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

namespace HeavyBallPEP.RecursiveGluing

open Real
open scoped RealInnerProductSpace

section HilbertSpace

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Baillon–Haddad cocoercivity defect of `(f, g)` between points `x, y ∈ E`:
    `I(x, y) = f(y) - f(x) - ⟪g(x), y - x⟫ - ½‖g(x) - g(y)‖²`. -/
noncomputable def coerciveDefect (f : E → ℝ) (g : E → E) (x y : E) : ℝ :=
  f y - f x - ⟪g x, y - x⟫ - (1 / 2 : ℝ) * ‖g x - g y‖ ^ 2

/-- `(f, g)` is $1$-smooth and convex on `E` iff its Baillon–Haddad cocoercivity defect is
    globally non-negative (`∀ x y : E, 0 ≤ coerciveDefect f g x y`). -/
def IsOneSmoothConvex (f : E → ℝ) (g : E → E) : Prop :=
  ∀ x y : E, 0 ≤ coerciveDefect f g x y

/-- **Universal Reference-Point `s-Composable` Functional** $U_\eta(x_s, x_e; z)$ on a real inner product space:
    $$U_\eta(x_s, x_e; z) = \frac{\eta^2}{2}\|x_s - z\|^2 - \frac{\eta^2}{2}\|x_e - z\|^2
      - \frac{1 - \eta}{2}\|g(x_e)\|^2 - (\eta - \eta^2)(f(x_e) - f(z))
      + \eta^2\langle x_s - x_e, g(z)\rangle - \frac{\eta(1 - \eta)}{2}\|g(z)\|^2.$$ -/
noncomputable def univSFunctional (f : E → ℝ) (g : E → E) (η : ℝ) (xs xe z : E) : ℝ :=
  (η ^ 2 / 2) * ‖xs - z‖ ^ 2 - (η ^ 2 / 2) * ‖xe - z‖ ^ 2 -
    ((1 - η) / 2) * ‖g xe‖ ^ 2 - (η - η ^ 2) * (f xe - f z) +
    (η ^ 2) * ⟪xs - xe, g z⟫ - (η * (1 - η) / 2) * ‖g z‖ ^ 2

/-- An operator `T : E → E` is **Universally `s-Composable`** at rate `η` for `(f, g)` if
    `0 ≤ univSFunctional f g η x (T x) z` holds for every start point `x` and **every** reference point `z ∈ E`. -/
def UnivSComposable (f : E → ℝ) (g : E → E) (T : E → E) (η : ℝ) : Prop :=
  ∀ x z : E, 0 ≤ univSFunctional f g η x (T x) z

/-- Silver contraction ratio `ρ = 1 + √2`. -/
noncomputable def silverRho : ℝ := 1 + Real.sqrt 2

/-- Recursive `s-join` bridge stepsize `μ_s(η) = 1 + (√2 - 1) / η`. -/
noncomputable def sJoinStep (η : ℝ) : ℝ := 1 + (Real.sqrt 2 - 1) / η

/-- Recursive `s-join` composition of two operators `T₁, T₂ : E → E` across gradient bridge step `μ_s(η)`:
    `x₀ ↦ T₂ (T₁ x₀ - μ_s(η) • g (T₁ x₀))`. -/
noncomputable def sJoinMap (g : E → E) (T₁ T₂ : E → E) (η : ℝ) (x₀ : E) : E :=
  let xa := T₁ x₀
  T₂ (xa - sJoinStep η • g xa)

/-- Recursive `f-join` composition of two operators `T₁, T₂ : E → E` across arbitrary bridge step `μ : ℝ`:
    `x₀ ↦ T₂ (T₁ x₀ - μ • g (T₁ x₀))`. -/
noncomputable def fJoinMap (g : E → E) (T₁ T₂ : E → E) (μ : ℝ) (x₀ : E) : E :=
  let xa := T₁ x₀
  T₂ (xa - μ • g xa)

/-- Exact closed-form optimal golden-ratio `f-join` bridge stepsize:
    `μ_f(η) = (5η - 2 + √(η² - 12η + 20)) / (4η)`. -/
noncomputable def fJoinOptStep (η : ℝ) : ℝ :=
  (5 * η - 2 + Real.sqrt (η ^ 2 - 12 * η + 20)) / (4 * η)

/-- Silver ratio positivity (`0 < 1 + √2`). -/
theorem silverRho_pos : 0 < silverRho := by
  unfold silverRho
  have h : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  linarith

/-- **Trivial $0$-Step Base Block (`m = 0, η = 1`):**
    The identity operator `id : E → E` is `UnivSComposable` at rate `η = 1` for every `(f, g)`,
    grounding the classical Silver / Grimmer–Shu–Wang plain-gradient-descent hierarchy at `m = 0`. -/
theorem id_univ_s_composable (f : E → ℝ) (g : E → E) :
    UnivSComposable f g id 1 := by
  intro x z
  unfold univSFunctional id
  simp [sub_self]

/-- **Direct Last-Iterate Objective Bound from `UnivSComposable`:**
    Specializing `UnivSComposable` at any stationary point `x_\star` (`g x_\star = 0`) with rate `η ∈ (0, 1)`
    immediately yields `f (T x₀) - f x_\star ≤ (η / (2 * (1 - η))) * ‖x₀ - x_\star‖²`. -/
theorem univ_s_composable_obj_bound {f : E → ℝ} {g : E → E} {T : E → E} {η : ℝ}
    (hT : UnivSComposable f g T η) (hη0 : 0 < η) (hη1 : η < 1)
    (x₀ xstar : E) (hg : g xstar = 0) :
    f (T x₀) - f xstar ≤ (η / (2 * (1 - η))) * ‖x₀ - xstar‖ ^ 2 := by
  have hU := hT x₀ xstar
  unfold univSFunctional at hU
  rw [hg, norm_zero, inner_zero_right] at hU
  have h1m : 0 < 1 - η := by linarith
  have hle : (η * (1 - η)) * (f (T x₀) - f xstar) ≤ (η ^ 2 / 2) * ‖x₀ - xstar‖ ^ 2 := by
    have hsub : η - η ^ 2 = η * (1 - η) := by ring
    rw [hsub] at hU
    have hterm1 : 0 ≤ (η ^ 2 / 2) * ‖T x₀ - xstar‖ ^ 2 := by positivity
    have hterm2 : 0 ≤ ((1 - η) / 2) * ‖g (T x₀)‖ ^ 2 := by positivity
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (1 - η))]
  have hmul : (f (T x₀) - f xstar) * (2 * (1 - η)) * η ≤ (η * ‖x₀ - xstar‖ ^ 2) * η := by
    linarith [hle]
  exact le_of_mul_le_mul_right hmul hη0

/-- **Exact 7-Weight Zero-Remainder Hilbert-Space `s-Join` Algebraic Identity:**
    For *any* vectors `x₀, xa, xe, z ∈ E`, *any* `(f, g)`, and *any* `η ≠ 0`, setting
    `y₀ = xa - sJoinStep η • g xa` and `ρ = 1 + √2`, `U_{η/ρ}(x₀, xe; z)` decomposes **identically**
    into a conic combination of four `U_η` evaluations and three Baillon–Haddad defects with
    **zero remainder**. -/
theorem univ_s_composable_sjoin_identity (f : E → ℝ) (g : E → E) (η : ℝ) (hη : η ≠ 0)
    (x₀ xa xe z : E) :
    let y₀ := xa - sJoinStep η • g xa
    univSFunctional f g (η / silverRho) x₀ xe z =
      (3 - 2 * Real.sqrt 2) * univSFunctional f g η x₀ xa z +
      (3 - 2 * Real.sqrt 2) * univSFunctional f g η y₀ xe z +
      (Real.sqrt 2 - 1) * univSFunctional f g η y₀ xe xa +
      (Real.sqrt 2 - 1) * univSFunctional f g η y₀ xe xe +
      ((5 * Real.sqrt 2 - 7) * η + (3 - 2 * Real.sqrt 2) * η ^ 2) * coerciveDefect f g xa z +
      ((3 - 2 * Real.sqrt 2) * η) * coerciveDefect f g xa xe +
      ((Real.sqrt 2 - 1) * η ^ 2) * coerciveDefect f g xe xa := by
  intro y₀
  unfold univSFunctional coerciveDefect
  set a : E := x₀ - z
  set b : E := xa - z
  set c : E := xe - z
  set ga : E := g xa
  set ge : E := g xe
  set gz : E := g z
  set μ : ℝ := sJoinStep η
  have h_x0_xe : x₀ - xe = a - c := by dsimp only [a, c]; abel
  have h_x0_xa : x₀ - xa = a - b := by dsimp only [a, b]; abel
  have h_y0_z : y₀ - z = b - μ • ga := by dsimp only [y₀, b, μ, ga]; abel
  have h_y0_xe : y₀ - xe = b - c - μ • ga := by dsimp only [y₀, b, c, μ, ga]; abel
  have h_y0_xa : y₀ - xa = -(μ • ga) := by dsimp only [y₀, μ, ga]; abel
  have h_xe_xa : xe - xa = c - b := by dsimp only [b, c]; abel
  have h_xa_xe : xa - xe = b - c := by dsimp only [b, c]; abel
  have h_z_xa : z - xa = -b := by dsimp only [b]; abel
  have h_xe_xe : xe - xe = (0 : E) := sub_self xe
  rw [h_x0_xe, h_x0_xa, h_y0_z, h_y0_xe, h_y0_xa, h_xe_xa, h_xa_xe, h_z_xa, h_xe_xe]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
    ← real_inner_self_eq_norm_sq,
    inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right,
    real_inner_smul_left, real_inner_smul_right]
  simp only [
    real_inner_comm b c, real_inner_comm b ga, real_inner_comm b ge,
    real_inner_comm c ga, real_inner_comm c ge,
    real_inner_comm ga ge, real_inner_comm ga gz]
  dsimp only [μ, sJoinStep, silverRho]
  set s : ℝ := Real.sqrt 2
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : s ^ 3 = 2 * s := by linear_combination s * hs2
  have hs4 : s ^ 4 = 4 := by linear_combination (s ^ 2 + 2) * hs2
  have hρ_ne : 1 + s ≠ 0 := by
    have hs0 : 0 ≤ s := Real.sqrt_nonneg 2
    linarith
  field_simp [hη, hρ_ne]
  ring_nf
  simp only [hs4, hs3, hs2]
  ring

/-- **Self-Inductive Hilbert-Space `s-Join` Doubling Theorem:**
    If `(f, g)` is $1$-smooth convex on `E` and `T₁, T₂ : E → E` are `UnivSComposable` at rate `η > 0`,
    then `sJoinMap g T₁ T₂ η` is `UnivSComposable` at rate `η / (1 + √2)`. -/
theorem univ_s_composable_sjoin {f : E → ℝ} {g : E → E} {T₁ T₂ : E → E} {η : ℝ}
    (hconv : IsOneSmoothConvex f g) (hT₁ : UnivSComposable f g T₁ η)
    (hT₂ : UnivSComposable f g T₂ η) (hη : 0 < η) :
    UnivSComposable f g (sJoinMap g T₁ T₂ η) (η / silverRho) := by
  intro x₀ z
  unfold sJoinMap
  set xa := T₁ x₀
  set y₀ := xa - sJoinStep η • g xa
  set xe := T₂ y₀
  rw [univ_s_composable_sjoin_identity f g η (ne_of_gt hη) x₀ xa xe z]
  have hs_gt : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs_lt : Real.sqrt 2 < (3 / 2 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hw1 : 0 ≤ 3 - 2 * Real.sqrt 2 := by linarith
  have hw2 : 0 ≤ Real.sqrt 2 - 1 := by linarith
  have hw3 : 0 ≤ (5 * Real.sqrt 2 - 7) * η + (3 - 2 * Real.sqrt 2) * η ^ 2 := by
    have h1 : 0 ≤ 5 * Real.sqrt 2 - 7 := by linarith
    nlinarith [sq_nonneg η]
  have hw4 : 0 ≤ (3 - 2 * Real.sqrt 2) * η := mul_nonneg hw1 (le_of_lt hη)
  have hw5 : 0 ≤ (Real.sqrt 2 - 1) * η ^ 2 := mul_nonneg hw2 (sq_nonneg η)
  have hU1 : 0 ≤ univSFunctional f g η x₀ xa z := hT₁ x₀ z
  have hU2 : 0 ≤ univSFunctional f g η y₀ xe z := hT₂ y₀ z
  have hU3 : 0 ≤ univSFunctional f g η y₀ xe xa := hT₂ y₀ xa
  have hU4 : 0 ≤ univSFunctional f g η y₀ xe xe := hT₂ y₀ xe
  have hI1 : 0 ≤ coerciveDefect f g xa z := hconv xa z
  have hI2 : 0 ≤ coerciveDefect f g xa xe := hconv xa xe
  have hI3 : 0 ≤ coerciveDefect f g xe xa := hconv xe xa
  nlinarith [mul_nonneg hw1 hU1, mul_nonneg hw1 hU2, mul_nonneg hw2 hU3, mul_nonneg hw2 hU4,
    mul_nonneg hw3 hI1, mul_nonneg hw4 hI2, mul_nonneg hw5 hI3]

/-- $k$-fold recursive `s-join` tree operator starting from base block `T₀ : E → E` of rate `η₀`:
    at level `0`, executes `T₀` (horizon `m`); at level `k + 1`, executes two level-`k` subtrees
    separated by gradient bridge step `sJoinStep (η₀ / silverRho ^ k)` (horizon `(m + 1) * 2^(k+1) - 1`). -/
noncomputable def iteratedSJoin (g : E → E) (T₀ : E → E) (η₀ : ℝ) : ℕ → (E → E)
  | 0 => T₀
  | k + 1 =>
    let Tk := iteratedSJoin g T₀ η₀ k
    sJoinMap g Tk Tk (η₀ / silverRho ^ k)

/-- Exact step-count recursion for `iteratedSJoin`: if `T₀` uses `m` gradient steps, then
    `iteratedSJoin g T₀ η₀ k` uses `(m + 1) * 2 ^ k - 1` gradient steps. -/
def iteratedHorizon (m k : ℕ) : ℕ := (m + 1) * 2 ^ k - 1

theorem iteratedHorizon_succ (m k : ℕ) :
    iteratedHorizon m (k + 1) = 2 * iteratedHorizon m k + 1 := by
  unfold iteratedHorizon
  have hpos : 1 ≤ (m + 1) * 2 ^ k := Nat.mul_pos (Nat.succ_pos m) (Nat.two_pow_pos k)
  rw [pow_succ, ← Nat.mul_assoc]
  generalize (m + 1) * 2 ^ k = X at hpos ⊢
  omega

/-- **All-$k$ Self-Inductive Fractal Tree Contraction Theorem:**
    For *any* $1$-smooth convex `(f, g)` on `E` and *any* base operator `T₀ : E → E` certified as
    `UnivSComposable f g T₀ η₀` (`η₀ > 0`), the $k$-fold recursive tree `iteratedSJoin g T₀ η₀ k`
    is `UnivSComposable` at rate `η₀ / (1 + √2)^k` for **every** `k ∈ ℕ`. -/
theorem univ_s_composable_iterated {f : E → ℝ} {g : E → E} {T₀ : E → E} {η₀ : ℝ}
    (hconv : IsOneSmoothConvex f g) (hT₀ : UnivSComposable f g T₀ η₀) (hη₀ : 0 < η₀) :
    ∀ k : ℕ, UnivSComposable f g (iteratedSJoin g T₀ η₀ k) (η₀ / silverRho ^ k)
  | 0 => by simpa [iteratedSJoin] using hT₀
  | k + 1 => by
    have ih := univ_s_composable_iterated hconv hT₀ hη₀ k
    have hρ : 0 < silverRho := silverRho_pos
    have hηk : 0 < η₀ / silverRho ^ k := div_pos hη₀ (pow_pos hρ k)
    have hstep := univ_s_composable_sjoin hconv ih ih hηk
    simpa [iteratedSJoin, div_div, pow_succ] using hstep
end HilbertSpace
end HeavyBallPEP.RecursiveGluing
