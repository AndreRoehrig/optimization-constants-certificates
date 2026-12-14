import C35b.Smooth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/- Heavy-Ball starts from rest. A schedule is a fixed finite list of admissible steps. -/
noncomputable section
namespace C35b
open Filter Set HeavyBallPEP.RecursiveGluing
open scoped RealInnerProductSpace Topology

structure Step where
  η : ℝ
  β : ℝ
  ηnonneg : 0 ≤ η
  βnonneg : 0 ≤ β
  βle : β ≤ 1

def gd (r : ℝ) (hr : 0 ≤ r) : Step := ⟨r, 0, hr, le_rfl, zero_le_one⟩

def idle : Step := gd 0 le_rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def advance (g : E → E) (p : E × E) (s : Step) : E × E :=
  let v := s.β • p.2 - s.η • g p.1
  (p.1 + v, v)

def run (S : List Step) (g : E → E) (x v : E) : E × E :=
  S.foldl (advance g) (x,v)

@[simp] theorem run_nil (g : E → E) (x v : E) : run [] g x v = (x,v) := rfl

theorem run_cons (s : Step) (S : List Step) (g : E → E) (x v : E) :
    run (s :: S) g x v = run S g (advance g (x,v) s).1 (advance g (x,v) s).2 := rfl

theorem run_append (S U : List Step) (g : E → E) (x v : E) :
    run (S ++ U) g x v = run U g (run S g x v).1 (run S g x v).2 := by
  simp [run, List.foldl_append]

@[simp] theorem run_gd (r : ℝ) (h : 0 ≤ r) (S : List Step) (g : E → E) (x v : E) :
    run (gd r h :: S) g x v = run S g (x - r • g x) (-(r • g x)) := by
  rw [run_cons]
  simp [gd, advance, sub_eq_add_neg]

@[simp] theorem run_idle (n : ℕ) (g : E → E) (x v : E) :
    (run (List.replicate n idle) g x v).1 = x := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, idle, run_gd]
    simpa [idle] using ih 0

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

structure Problem where
  d : ℕ
  pos : 0 < d
  f : Space d → ℝ
  g : Space d → Space d
  sm : Smooth f g
  x₀ : Space d
  z : Space d
  minimum : ∀ x, f z ≤ f x
  start : ‖x₀ - z‖ ≤ 1

def trivialProblem : Problem where
  d := 1
  pos := Nat.zero_lt_one
  f := fun _ => 0
  g := fun _ => 0
  x₀ := 0
  z := 0
  sm := smooth_of_defect (by intro x y; simp [coerciveDefect])
  minimum := fun _ => le_rfl
  start := by simp

instance : Nonempty Problem := ⟨trivialProblem⟩

def gap (S : List Step) (P : Problem) : ℝ :=
  P.f (run S P.g P.x₀ 0).1 - P.f P.z

def worst (S : List Step) : ℝ := ⨆ P : Problem, gap S P

def error (T : ℕ) : ℝ := ⨅ S : {S : List Step // S.length = T}, worst S.val

def exponent : ℝ := liminf (fun T : ℕ => -Real.log (error T) / Real.log T) atTop

def silver : ℝ := Real.log (1 + Real.sqrt 2) / Real.log 2

def growth (S : List Step) : ℝ := (S.map fun s => 2 + 2 * s.η).prod

theorem growth_nonneg (S : List Step) : 0 ≤ growth S := by
  induction S with
  | nil => simp [growth]
  | cons s S ih =>
    have hs := s.ηnonneg
    simp only [growth, List.map_cons, List.prod_cons] at *
    positivity

theorem run_norm (S : List Step) (P : Problem) (x v : Space P.d) :
    ‖(run S P.g x v).1 - P.z‖ ≤ growth S * (‖x-P.z‖ + ‖v‖) := by
  induction S generalizing x v with
  | nil => simp [growth]
  | cons s S ih =>
    rw [run_cons]
    refine (ih _ _).trans ?_
    change _ ≤ ((2 + 2*s.η)*growth S) * _
    rw [mul_comm (2 + _), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (growth_nonneg S)
    let w := s.β • v - s.η • P.g x
    have hs := P.sm.lip x P.z
    rw [P.sm.stationary P.z P.minimum, sub_zero] at hs
    have hw : ‖w‖ ≤ ‖v‖ + s.η * ‖x-P.z‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg s.βnonneg,
        abs_of_nonneg s.ηnonneg]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) s.βle)
        (mul_le_mul_of_nonneg_left hs s.ηnonneg)
    change ‖x + w - P.z‖ + ‖w‖ ≤ _
    rw [add_sub_right_comm]
    linarith [norm_add_le (x-P.z) w, norm_nonneg (x-P.z),
      mul_nonneg s.ηnonneg (norm_nonneg v)]

theorem gap_bounded (S : List Step) : BddAbove (range (gap S)) := by
  use (growth S)^2 / 2
  rintro _ ⟨P, rfl⟩
  let x := (run S P.g P.x₀ 0).1
  have h := P.sm.descent P.z (x - P.z)
  rw [add_sub_cancel, P.sm.stationary P.z P.minimum, inner_zero_left, add_zero] at h
  have hb := run_norm S P P.x₀ 0
  rw [norm_zero, add_zero] at hb
  have ha : ‖x-P.z‖ ≤ growth S :=
    hb.trans (mul_le_of_le_one_right (growth_nonneg S) P.start)
  change P.f x - P.f P.z ≤ _
  nlinarith [norm_nonneg (x-P.z)]

theorem gap_le_worst (S : List Step) (P : Problem) : gap S P ≤ worst S :=
  le_ciSup (gap_bounded S) P

theorem worst_nonneg (S : List Step) : 0 ≤ worst S := by
  exact le_trans (sub_nonneg.mpr (trivialProblem.minimum _)) (gap_le_worst S trivialProblem)

theorem error_le_worst {T : ℕ} (S : List Step) (h : S.length = T) : error T ≤ worst S := by
  have hb : BddBelow (range fun s : {S : List Step // S.length = T} => worst s.val) := by
    exact ⟨0, by rintro _ ⟨s, rfl⟩; exact worst_nonneg _⟩
  exact ciInf_le hb ⟨S,h⟩

theorem le_error {T : ℕ} {b : ℝ} (h : ∀ S : List Step, S.length = T → b ≤ worst S) :
    b ≤ error T := by
  let _ : Nonempty {S : List Step // S.length = T} :=
    ⟨⟨List.replicate T idle, List.length_replicate⟩⟩
  exact le_ciInf (fun s => h s.val s.property)

end C35b
