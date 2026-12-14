module

public import C85.Series

@[expose] public section
noncomputable section
open Finset PowerSeries
namespace C85
variable {A : Type} [Ring A] [Algebra ℂ A]

def defect (l k : A⟦X⟧) : A⟦X⟧ :=
  PowerSeries.mk fun m => coeff (m+1) l - coeff (m+1) k + if m = 0 then 1 else 0

omit [Algebra ℂ A] in
theorem defect_eq (l k : A⟦X⟧) (he : coeff 0 l = coeff 0 k) :
    defect l k * X^2 = l*X - k*X + X^2 := by
  apply PowerSeries.ext
  intro m
  match m with
  | 0 => simp [pow_two,← mul_assoc]
  | 1 => simp [pow_two,← mul_assoc,he]
  | m+2 =>
    rw [coeff_mul_X_pow,map_add,map_sub,xsucc,xsucc,coeff_X_pow]
    simp [defect]

def run (n : ℕ) (d : A⟦X⟧) : ℕ → A
  | 0 => 1
  | m+1 => ((n:ℂ) / (m+1:ℕ)) • ∑ i : Fin (m+1), run n d i.val * coeff (m+1-i.val) d
termination_by m => m
decreasing_by exact i.isLt

def flow (n : ℕ) (d : A⟦X⟧) := PowerSeries.mk (run n d)

theorem flow_eq (n : ℕ) (hn : 0 < n) (d : A⟦X⟧) (hd : coeff 0 d = 0) :
    E (n:ℝ)⁻¹ (flow n d) = flow n d * d := by
  apply PowerSeries.ext
  intro m
  rw [coeff_tail,hd,mul_zero,add_zero]
  simp only [flow,E,coeff_mk]
  cases m with
  | zero => simp
  | succ m =>
    rw [run,smul_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
    have hh : ((m+1:ℕ):ℂ) * (n:ℂ)⁻¹ * ((n:ℂ)/(m+1:ℕ)) = 1 := by
      have h1 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      have h2 : ((m+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      field_simp
    rw [hh,one_smul]

theorem run_comm (n : ℕ) (d : A⟦X⟧) (b : A) (hb : ∀ j, Commute b (coeff j d))
    (m : ℕ) : Commute b (run n d m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => rw [run]; exact Commute.one_right _
    | succ m =>
      rw [run]
      unfold Commute SemiconjBy
      rw [Algebra.mul_smul_comm,Algebra.smul_mul_assoc,mul_sum,sum_mul]
      exact congrArg _ (sum_congr rfl fun i _ => ((ih i.val i.isLt).mul_right (hb _)).eq)

theorem remove_defect (n : ℕ) (hn : 0 < n) (u : A) (l k : A⟦X⟧)
    (he : coeff 0 l = coeff 0 k) (hd : coeff 0 (defect l k) = 0)
    (hc : ∀ j, Commute u (coeff j (defect l k)))
    (hl : ∀ i j, Commute (coeff i l) (coeff j (defect l k))) :
    let r := flow n (defect l k)
    (C u + l*X + X^2)*r = r*(C u + k*X) + deriv (n:ℝ)⁻¹ r := by
  intro r
  have h1 : C u * r = r * C u := by
    apply PowerSeries.ext; intro m
    rw [coeff_C_mul,coeff_mul_C]
    simpa only [r,flow,coeff_mk] using (run_comm n _ u hc m).eq
  have h2 : l*r = r*l := by
    apply PowerSeries.ext; intro m
    rw [coeff_mul,coeff_mul,← Finset.Nat.sum_antidiagonal_swap]
    refine sum_congr rfl fun i _ => ?_
    simp only [r,flow,coeff_mk]
    exact (run_comm n _ _ (hl _) _).eq
  have h3 : deriv (n:ℝ)⁻¹ r = r * (l*X - k*X + X^2) := by
    rw [deriv,← defect_eq l k he,← mul_assoc]
    exact congrArg (· * X^2) (flow_eq n hn _ hd)
  rw [add_mul,add_mul,h1,mul_assoc l X,← (commute_X r).eq,
      ← mul_assoc l r,h2,← (commute_X_pow r 2).eq,h3]
  simp only [mul_add,mul_sub,mul_assoc]
  abel

end C85
