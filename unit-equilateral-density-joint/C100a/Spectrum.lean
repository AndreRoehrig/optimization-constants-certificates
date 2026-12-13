module

public import C100a.Finite
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace C100a
noncomputable section

def linear : ℝ := (K:ℝ) + A
def quadratic : ℝ := (G:ℝ) - A

/-- Positive root of the quadratic forced by the certificate. -/
def cutoff : ℝ :=
  (Real.sqrt (linear^2 + 4*quadratic*B) - linear) / (2*quadratic)

theorem positive_denom : 0 < 2*quadratic := by norm_num [quadratic,G,A]

def radius (sc : Nat) (q : Key) : ℝ :=
  Real.sqrt (((q.1 : ℝ) + q.2 * Real.sqrt 33) / sc)

def kernel (C : Cert) (J : ℝ → ℝ) (t : ℝ) : ℝ :=
  action C.shells (fun q => J (radius C.scale q * t))

def Floor (C : Cert) (J : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → (A : ℝ) ≤ kernel C J t

/-- All frequencies, including the constant coefficient. -/
structure Spectrum (ι : Type) [Zero ι] (sc : Nat) (d : ℝ) (F : Key → ℝ)
    (J : ℝ → ℝ) where
  mass : ι → ℝ
  freq : ι → ℝ
  pos : ∀ i, 0 ≤ mass i
  nonneg : ∀ i, 0 ≤ freq i
  atom : mass 0 = d^2
  dc : freq 0 = 0
  energy : HasSum mass d
  pairs : ∀ q : Key, HasSum (fun i => mass i * J (radius sc q * freq i)) (F q)

variable {ι : Type} [Zero ι] {sc : Nat} {d : ℝ} {F : Key → ℝ} {J : ℝ → ℝ} {C : Cert}

theorem sum_action (S : Spectrum ι sc d F J) (ws : List Weight) :
    HasSum (fun i => S.mass i * action ws (fun q => J (radius sc q * S.freq i)))
      (action ws F) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [action_cons]
    refine (((S.pairs w.1).mul_left (w.2 : ℝ)).add ih).congr_fun ?_
    intro i
    rw [action_cons]
    ring

theorem kernel_zero {witness : Joint.Pair} (hc : Joint.check witness C = true) (hJ : J 0 = 1) : kernel C J 0 = (G : ℝ) := by
  simp only [Joint.check, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1.1.2]
  simp [kernel, action, Cert.total, hJ, Function.comp_def]

theorem radial_lower {witness : Joint.Pair} (hc : Joint.check witness C = true) (hJ : J 0 = 1) (floor : Floor C J)
    (S : Spectrum ι C.scale d F J) :
    (A : ℝ) * d + ((G : ℝ) - A) * d^2 ≤ action C.shells F := by
  classical
  have atom : HasSum (fun i : ι => if i = 0 then ((G : ℝ) - A)*d^2 else 0)
      (((G : ℝ) - A)*d^2) := hasSum_ite_eq (0 : ι) _
  have small := (S.energy.mul_left (A : ℝ)).add atom
  refine hasSum_le ?_ small (sum_action S C.shells)
  intro i
  change (A : ℝ) * S.mass i + (if i = 0 then _ else 0) ≤ S.mass i * kernel C J (S.freq i)
  by_cases hi : i = 0
  · subst i
    rw [ite_eq_left rfl, S.dc, S.atom, kernel_zero hc hJ]
    exact le_of_eq (by ring)
  · rw [ite_eq_right hi, add_zero, mul_comm]
    exact mul_le_mul_of_nonneg_left (floor _ (S.nonneg i)) (S.pos i)

theorem clear_quadratic
    (h : linear*d + quadratic*d^2 ≤ (B:ℝ)) : d ≤ cutoff := by
  rw [cutoff,le_div_iff₀ positive_denom,le_sub_iff_add_le]
  apply Real.le_sqrt_of_sq_le
  have hq : 0 ≤ 4*quadratic := by norm_num [quadratic,G,A]
  linarith only [mul_le_mul_of_nonneg_left h hq]

/-- This bracket is checked by squaring rationals, without floating-point arithmetic. -/
theorem cutoff_bracket :
    547646912172 / 10^12 < cutoff ∧ cutoff < 547646912173 / 10^12 := by
  rw [cutoff,lt_div_iff₀ positive_denom,lt_sub_iff_add_lt,
    div_lt_iff₀ positive_denom,sub_lt_iff_lt_add]
  constructor
  · apply Real.lt_sqrt_of_sq_lt
    norm_num [linear,quadratic,K,G,A,B]
  · rw [Real.sqrt_lt (by norm_num [linear,quadratic,K,G,A,B])
      (by norm_num [linear,quadratic,K,G,A])]
    norm_num [linear,quadratic,K,G,A,B]

theorem density_le {witness : Joint.Pair} (hc : Joint.check witness C = true)
    (laws : ∀ P ∈ C.blocks, Nonempty (Law C.scale P d F))
    (S : Spectrum ι C.scale d F J) (hJ : J 0 = 1) (floor : Floor C J) :
    d ≤ cutoff := by
  apply clear_quadratic
  unfold linear quadratic
  linarith only [finite_inequality hc laws, radial_lower hc hJ floor S]

end
end C100a
