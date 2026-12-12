module

public import C100aNative.Jet
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace C100a.Jet
noncomputable section

def eval : Coefs → ℝ → ℝ
  | [],_ => 0
  | a::p,t => (a : ℝ) + t * eval p t

@[simp] theorem eval_zero (p : Coefs) : eval p 0 = (initial p : ℝ) := by
  cases p <;> simp [eval, initial]

@[simp] theorem eval_one (p : Coefs) : eval p 1 = (p.sum : ℝ) := by
  induction p with
  | nil => simp [eval]
  | cons a p ih => simp [eval, ih]

theorem eval_add (p q : Coefs) (t : ℝ) :
    eval (add p q) t = eval p t + eval q t := by
  induction p generalizing q with
  | nil => simp [eval, add]
  | cons a p ih =>
    cases q with
    | nil => simp [eval, add]
    | cons b q => simp only [eval, add, Int.cast_add, ih]; ring

theorem eval_times (p : Coefs) (k : Int) (t : ℝ) :
    eval (times k p) t = (k:ℝ) * eval p t := by
  induction p with
  | nil => simp [times,eval]
  | cons a p ih =>
    change eval ((k*a)::times k p) t = _
    rw [eval, ih, eval, Int.cast_mul]
    ring

theorem eval_aux (p : Coefs) (k : Nat) (t : ℝ) :
    eval (derivAux (k+1) p) t = eval (derivAux k p) t + eval p t := by
  induction p generalizing k with
  | nil => simp [eval,derivAux]
  | cons a p ih =>
    simp only [derivAux, eval, ih (k+1), Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one]
    ring

theorem eval_diff (a : Int) (p : Coefs) (t : ℝ) :
    eval (diff (a::p)) t = eval p t + t*eval (diff p) t := by
  change eval (derivAux (0+1) p) t = _
  rw [eval_aux]
  cases p <;> simp [diff,derivAux,eval,add_comm]

theorem eval_deriv (p : Coefs) (x : ℝ) :
    HasDerivAt (eval p) (eval (diff p) x) x := by
  induction p with
  | nil => simpa [diff,derivAux,show eval [] = fun _ => 0 from rfl] using hasDerivAt_const x (0:ℝ)
  | cons a p ih =>
    rw [eval_diff]
    have h := ((hasDerivAt_id' x).mul ih).const_add (a:ℝ)
    rw [one_mul] at h
    exact h

theorem eval_abs (p : Coefs) {t : ℝ} (ht : |t| ≤ 1) :
    |eval p t| ≤ (norm1 p : ℝ) := by
  induction p with
  | nil => simp [norm1,eval]
  | cons a p ih =>
    rw [eval]
    have hs : norm1 (a::p) = a.natAbs + norm1 p := rfl
    rw [hs, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
    refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans ih

def approx (p : Coefs) (t : ℝ) := eval p t / (factor : ℝ)

theorem factor_pos : 0 < (factor : ℝ) := by norm_num [factor]

theorem approx_deriv (p : Coefs) (x : ℝ) :
    HasDerivAt (approx p) (approx (diff p) x) x :=
  (eval_deriv p x).div_const _

theorem deriv_bound {n : Nat} {p : Coefs} (hp : validPiece n p = true)
    {t : ℝ} (ht : |t| ≤ 1) : |approx (diff p) t| ≤ 3 := by
  simp only [validPiece, Bool.and_eq_true, decide_eq_true_eq] at hp
  have h : (norm1 (diff p) : ℝ) ≤ 3 * (factor : ℝ) := by
    have hh := hp.1.2
    norm_num [factor] at hh ⊢
    exact_mod_cast hh
  unfold approx
  rw [abs_div, abs_of_pos factor_pos, div_le_iff₀ factor_pos]
  exact (eval_abs _ ht).trans h

theorem residual_eval (n : Nat) (p : Coefs) (t : ℝ) :
    eval (residual n p) t = (n+t)*(eval (diff (diff p)) t + eval p t) +
      eval (diff p) t := by
  simp only [residual, eval_add, eval_times, eval, Int.cast_natCast, Int.cast_zero]
  ring

/-- At the singular origin the constant residual coefficient vanishes. -/
theorem residual_bound {n : Nat} {p : Coefs} (hp : validPiece n p = true)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    |(approx (diff (diff p)) t + approx p t) + approx (diff p) t / (n+t)| ≤
      (1:ℝ)/10^25 := by
  simp only [validPiece, Bool.and_eq_true, decide_eq_true_eq] at hp
  have he : (norm1 (residual n p) : ℝ) ≤ 10^15 := by
    have hh := hp.1.1.2
    norm_num [tolerance] at hh ⊢
    exact_mod_cast hh
  have habs : |t| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2.le
  have hnt : 0 < (n:ℝ)+t := add_pos_of_nonneg_of_pos (by positivity) ht.1
  have key : |eval (residual n p) t| ≤ ((n:ℝ)+t)*10^15 := by
    by_cases hn : n = 0
    · subst n
      have hz : initial (residual 0 p) = 0 := by simpa using hp.1.1.1
      generalize residual 0 p = q at he hz ⊢
      cases q with
      | nil => have := ht.1; simp [eval]; positivity
      | cons a q =>
        simp [initial] at hz
        subst a
        have hq : (norm1 q : ℝ) ≤ 10^15 := by simpa [norm1] using he
        simp only [eval, Int.cast_zero, zero_add, abs_mul, abs_of_pos ht.1, Nat.cast_zero]
        exact mul_le_mul_of_nonneg_left ((eval_abs q habs).trans hq) ht.1.le
    · have h1 : (1:ℝ) ≤ (n:ℝ)+t := by
        have : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        linarith [ht.1]
      exact (eval_abs _ habs).trans (he.trans (le_mul_of_one_le_left (by norm_num) h1))
  have hf := factor_pos
  have eq : approx (diff (diff p)) t + approx p t + approx (diff p) t / (n+t) =
      eval (residual n p) t / (((n:ℝ)+t) * factor) := by
    rw [residual_eval]
    unfold approx
    field_simp
  rw [eq, abs_div, abs_of_pos (mul_pos hnt hf), div_le_iff₀ (mul_pos hnt hf)]
  apply key.trans
  norm_num [factor]
  linarith
end
end C100a.Jet
