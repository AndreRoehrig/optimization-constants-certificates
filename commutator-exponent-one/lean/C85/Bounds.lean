module

public import C85.Rows
public import Mathlib.Analysis.InnerProductSpace.StarOrder
open scoped ComplexOrder
@[expose] public section
noncomputable section
namespace C85
open Finset PowerSeries Optim.Commutators
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {n : ℕ} {q R : ℝ} {u v : Op H} {b : Fin n → Op H}

def mu (q : ℝ) := (2*q)⁻¹
theorem weight (hq : 1 ≤ q) (i : Fin n) :
    ‖similarityWeight (mu q) i‖ * q^(n-i.val) = q*(1/2:ℝ)^(n-1-i.val) := by
  have hp : 0 < q := by linarith
  unfold similarityWeight mu
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    show n-i.val = n-1-i.val+1 by omega,pow_succ,← mul_assoc,← mul_pow]
  rw [show (2*q)⁻¹*q = 1/2 by field_simp,mul_comm]

theorem sum_w (n : ℕ) : (∑ i : Fin n,(1/2:ℝ)^(n-1-i.val)) ≤ 2 := by
  have he : (∑ i : Fin n,(1/2:ℝ)^(n-1-i.val)) =
      ∑ j ∈ range n, (1/2:ℝ)^j := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Eq.trans ?_ (Equiv.sum_comp (Fin.revPerm (n := n)) (fun i => (1/2:ℝ)^i.val))
    apply sum_congr rfl
    intro i _
    change _ = (1/2:ℝ)^(n-(i.val+1))
    rw [show n-1-i.val=n-(i.val+1) by omega]
  rw [he,geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
  rw [show ((1/2:ℝ)^n-1)/(1/2-1) = 2-2*(1/2)^n by ring]
  linarith [show 0 ≤ (1/2:ℝ)^n by positivity]

theorem column (hn : 0 < n) (hq : 1 ≤ q) (hr : 0 ≤ R)
    (hb : ∀ i, ‖b i‖ ≤ q^(n-i.val)*R) :
    ‖lastColumn hn (fun i => similarityWeight (mu q) i • b i)‖ ≤ 2*q*R := by
  refine (norm_lastColumn_le hn _).trans ?_
  calc
    _ ≤ ∑ i : Fin n, q*(1/2:ℝ)^(n-1-i.val)*R := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_smul,← weight hq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum,mul_comm 2 q]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_w n) (by linarith)) hr

theorem corner (hn : 2 ≤ n) (hq : 1 ≤ q) (hr : 1 ≤ R)
    (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (hb : ∀ i, ‖b i‖ ≤ q^(n-i.val)) :
    ‖templateResidual (by omega) 1 u v b ⟨0,by omega⟩‖ ≤ 5 * R * q * q^n := by
  have he : templateResidual (by omega) 1 u v b ⟨0,by omega⟩ =
      Optim.Commutators.commutator v (b ⟨0,by omega⟩) + b ⟨1,by omega⟩ +
       b ⟨0,by omega⟩ * Optim.Commutators.commutator u (b (lastIndex n (by omega))) := by
    simp [templateResidual,previousValue,nextWeightedValue,lastIndex,show 1 < n by omega,
      show 0 ≠ n-1 by omega,Optim.Commutators.commutator]
  have hp : 0 ≤ q := by linarith
  have hr0 : 0 ≤ R := by linarith
  have comm (x y : Op H) :
      ‖Optim.Commutators.commutator x y‖ ≤ 2*‖x‖*‖y‖ := by
    exact (norm_sub_le ..).trans ((add_le_add (norm_mul_le x y) (norm_mul_le y x)).trans
      (le_of_eq (by ring)))
  have h0 : ‖b ⟨0,by omega⟩‖ ≤ q^n := by simpa using hb ⟨0,by omega⟩
  have h1 : ‖b ⟨1,by omega⟩‖ ≤ q^n :=
    (hb _).trans (pow_le_pow_right₀ hq (Nat.sub_le ..))
  have hlast : ‖b (lastIndex n (by omega))‖ ≤ q := by
    have h := hb (lastIndex n (by omega))
    rwa [lastIndex_val, show n-(n-1)=1 by omega,pow_one] at h
  rw [he]
  refine (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans
    (add_le_add (comm ..) h1)) ((norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_left (comm ..) (norm_nonneg _)))).trans ?_)
  calc
    _ ≤ 2*R*q^n + q^n + q^n*(2*R*q) := by gcongr
    _ ≤ _ := by
      have hrq := one_le_mul_of_one_le_of_one_le hr hq
      nlinarith [mul_le_mul_of_nonneg_right hrq (pow_nonneg hp n),
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hr0 hq) (pow_nonneg hp n)]

variable [Nontrivial H]

theorem norms (hn : 2 ≤ n) (hq : 1 ≤ q) (hr : (n:ℝ) ≤ R)
    (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (hb : ∀ i, ‖b i‖ ≤ q^(n-i.val)) :
    ‖matrixSimilarity (mu q) (templateD (by omega) 1 u v b)‖ *
    ‖matrixSimilarity (mu q) (templateX (by omega) 1 b)‖ ≤ 24 * R * q^2 := by
  have hn' : 0 < n := by omega
  let : Nonempty (Fin n) := ⟨lastIndex n hn'⟩
  have hq' : 0 < q := by linarith
  have hr' := (Nat.cast_nonneg (α := ℝ) n).trans hr
  have hm : 0 < mu q := by unfold mu; positivity
  have hmi : mu q ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hinv : ‖((mu q:ℝ):ℂ)⁻¹‖ = 2*q := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm,mu, inv_inv]
  rw [matrixSimilarity_templateD _ _ hm.ne',matrixSimilarity_templateX _ _ hm.ne']
  simp only [Complex.ofReal_one,inv_one, one_smul]
  have hx := column hn' hq zero_le_one (b := b) (fun i => by simpa using hb i)
  have hd := column hn' hq hr' (b := fun i => b i * u) (fun i =>
    (norm_mul_le ..).trans (mul_le_mul (hb i) hu (norm_nonneg _) (by positivity)))
  have hl (x : Op H) :
      ‖((mu q:ℝ):ℂ)⁻¹ • lowerShiftWith (n := n) x‖ ≤ (2*q) * ‖x‖ := by
    rw [norm_smul,hinv]
    exact mul_le_mul_of_nonneg_left (norm_lowerShiftWith_le hn' _) (by positivity)
  have hw : ‖((mu q:ℝ):ℂ) • weightedUpperShift (A := Op H) n‖ ≤ R := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm]
    exact (mul_le_mul hmi (norm_weightedUpperShift_le _) (norm_nonneg _) zero_le_one).trans
      (by simpa using hr)
  rw [show 24*R*q^2 = (6*R*q)*(4*q) by ring]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
  · refine (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans
      (add_le_add ((norm_add_le ..).trans (add_le_add (hl u) (norm_cstarDiagonal v).le)) hw))
        hd).trans ?_)
    nlinarith [le_mul_of_one_le_right hr' hq,mul_le_mul_of_nonneg_left hu hq'.le]
  · refine (norm_add_le ..).trans ((add_le_add (hl 1) hx).trans ?_)
    rw [norm_one]
    linarith

end C85
