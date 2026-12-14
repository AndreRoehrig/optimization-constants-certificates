module

/-
Adapted from Jacob (@Jac0xb), c85a-norm-bound-lean, Apache 2.0, see LICENSE-Jac0xb.
https://github.com/Jac0xb/c85a-norm-bound-lean/tree/7c12274da164abad86083eacdfd0a8f87063189d
Combined excerpts from Basic, IncidenceBound, MatrixTemplate, MatrixCollapse and
HilbertCuntz. Removed the nonlinear solver, the special rescaling and unused
results. Updated imports and proofs for Lean 4.36.
-/
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Optim.Commutators
open scoped ComplexOrder Classical Matrix.Norms.L2Operator
abbrev XVector (n : ℕ) (A : Type*) := Fin n → A
theorem norm_cstarMatrix_ofMatrix_complex {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℂ) :
    ‖CStarMatrix.ofMatrix M‖ = ‖M‖ := by
  let : NonUnitalCStarAlgebra (Matrix κ κ ℂ) :=
    { smul_assoc := fun x y z ↦ by simp
      smul_comm := fun x y z ↦ (Matrix.mul_smul _ _ _).symm }
  exact NonUnitalStarAlgHom.norm_map
    (CStarMatrix.ofMatrixStarAlgEquiv :
      Matrix κ κ ℂ ≃⋆ₐ[ℂ] CStarMatrix κ κ ℂ)
    (CStarMatrix.ofMatrixStarAlgEquiv :
      Matrix κ κ ℂ ≃⋆ₐ[ℂ] CStarMatrix κ κ ℂ).injective M
def commutator {A : Type*} [Mul A] [Sub A] (a b : A) : A := a * b - b * a
abbrev BoundedOperator (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :=
  H →L[ℂ] H
noncomputable def m_H (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] (ε : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ D X : BoundedOperator H, ‖commutator D X - 1‖ ≤ ε ∧ r = ‖D‖ * ‖X‖}

noncomputable def C85a (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] : ℝ :=
  Filter.limsup
    (fun ε : ℝ => Real.log (m_H H ε) / Real.log (Real.log (1 / ε)))
    (nhdsWithin 0 (Set.Ioi 0))

/-- Apply the scalar inclusion `ℂ → A` entrywise to a square C⋆ matrix. -/
def scalarCStarMatrixHom {κ A : Type*} [Fintype κ]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    CStarMatrix κ κ ℂ →⋆ₙₐ[ℂ] CStarMatrix κ κ A :=
  CStarMatrix.mapₙₐ (StarAlgHom.ofId ℂ A).toNonUnitalStarAlgHom

@[simp]
theorem scalarCStarMatrixHom_apply {κ A : Type*} [Fintype κ]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (M : CStarMatrix κ κ ℂ) (i j : κ) :
    scalarCStarMatrixHom (A := A) M i j = algebraMap ℂ A (M i j) := rfl

theorem scalarCStarMatrixHom_injective {κ A : Type*} [Fintype κ]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A] :
    Function.Injective (scalarCStarMatrixHom (κ := κ) (A := A)) := by
  exact CStarMatrix.map_injective (algebraMap_isometry ℂ A).injective

theorem norm_scalarCStarMatrixHom {κ A : Type*} [Fintype κ]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (M : CStarMatrix κ κ ℂ) :
    ‖scalarCStarMatrixHom (A := A) M‖ = ‖M‖ :=
  NonUnitalStarAlgHom.norm_map _ scalarCStarMatrixHom_injective M

section ConstantDiagonal

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The constant diagonal matrix with diagonal entry `a`. -/
def cstarDiagonal {κ : Type*} [Fintype κ] (a : A) : CStarMatrix κ κ A :=
  CStarMatrix.ofMatrix (Matrix.diagonal fun _ => a)

omit [PartialOrder A] [StarOrderedRing A] in
@[simp]
theorem cstarDiagonal_apply {κ : Type*} [Fintype κ] (a : A) (i j : κ) :
    cstarDiagonal (κ := κ) a i j = if i = j then a else 0 := by
  rw [cstarDiagonal]
  exact Matrix.diagonal_apply _ _ _

/-- Constant diagonal matrices form a star algebra embedding. -/
def cstarDiagonalStarAlgHom {κ : Type*} [Fintype κ] [Nonempty κ] :
    A →⋆ₐ[ℂ] CStarMatrix κ κ A where
  toFun := cstarDiagonal
  map_zero' := by
    apply CStarMatrix.ext
    intro i j
    change Matrix.diagonal (fun _ : κ => (0 : A)) i j = (0 : Matrix κ κ A) i j
    rw [Matrix.diagonal_zero]
  map_add' a b := by
    apply CStarMatrix.ext
    intro i j
    change Matrix.diagonal (fun _ : κ => a + b) i j =
      (Matrix.diagonal (fun _ : κ => a) + Matrix.diagonal (fun _ : κ => b)) i j
    rw [Matrix.diagonal_add]
  map_one' := by
    apply CStarMatrix.ext
    intro i j
    change Matrix.diagonal (fun _ : κ => (1 : A)) i j = (1 : Matrix κ κ A) i j
    rw [Matrix.diagonal_one]
  map_mul' a b := by
    apply CStarMatrix.ext
    intro i j
    change Matrix.diagonal (fun _ : κ => a * b) i j =
      (Matrix.diagonal (fun _ : κ => a) * Matrix.diagonal (fun _ : κ => b)) i j
    rw [Matrix.diagonal_mul_diagonal]
  commutes' z := by
    apply CStarMatrix.ext
    intro i j
    rw [cstarDiagonal_apply, CStarMatrix.algebraMap_apply]
  map_star' a := by
    ext i j
    rw [CStarMatrix.star_apply, cstarDiagonal_apply, cstarDiagonal_apply]
    by_cases h : i = j
    · subst j
      simp
    · simp [h, Ne.symm h]

omit [PartialOrder A] [StarOrderedRing A] in
theorem cstarDiagonalStarAlgHom_injective {κ : Type*} [Fintype κ] [Nonempty κ] :
    Function.Injective (cstarDiagonalStarAlgHom (κ := κ) (A := A)) := by
  intro a b hab
  let i : κ := Classical.arbitrary κ
  have hij := congrFun (congrFun hab i) i
  simpa [cstarDiagonalStarAlgHom, cstarDiagonal_apply] using hij

/-- A constant diagonal matrix has exactly the norm of its entry. -/
@[simp]
theorem norm_cstarDiagonal {κ : Type*} [Fintype κ] [Nonempty κ] (a : A) :
    ‖cstarDiagonal (κ := κ) a‖ = ‖a‖ :=
  NonUnitalStarAlgHom.norm_map
    (cstarDiagonalStarAlgHom (κ := κ) (A := A))
    (cstarDiagonalStarAlgHom_injective (κ := κ) (A := A)) a

end ConstantDiagonal
section Template
open scoped Matrix.Norms.L2Operator

open CStarMatrix WithCStarModule

open scoped ComplexOrder Classical

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The scalar lower shift, written as a cut-down cyclic permutation. -/
def scalarLowerShift (n : ℕ) : CStarMatrix (Fin n) (Fin n) ℂ :=
  CStarMatrix.ofMatrix
    (Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) = 0 then 0 else 1) *
      Equiv.Perm.permMatrix ℂ (finRotate n).symm)

@[simp]
theorem scalarLowerShift_apply (n : ℕ) (i j : Fin n) :
    scalarLowerShift n i j = if (j : ℕ) + 1 = (i : ℕ) then 1 else 0 := by
  rw [scalarLowerShift]
  change (Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) = 0 then (0 : ℂ) else 1) *
    Equiv.Perm.permMatrix ℂ (finRotate n).symm) i j = _
  rw [Matrix.diagonal_mul]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]
  by_cases hi : (i : ℕ) = 0
  · simp [hi]
  · have : NeZero n := i.neZero
    have hi' : i ≠ 0 := by
      intro h
      apply hi
      simp [h]
    have hrot : ((finRotate n).symm i : ℕ) = (i : ℕ) - 1 :=
      coe_finRotate_symm_of_ne_zero hi'
    simp only [hi, ite_false, one_mul]
    have hiff : ((finRotate n).symm i = j) ↔
        (j : ℕ) + 1 = (i : ℕ) := by
      rw [Fin.ext_iff, hrot]
      omega
    simp only [hiff]

/-- The lower shift is a contraction. -/
theorem norm_scalarLowerShift_le (n : ℕ) : ‖scalarLowerShift n‖ ≤ 1 := by
  rw [scalarLowerShift, norm_cstarMatrix_ofMatrix_complex]
  calc
    ‖Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) = 0 then 0 else 1) *
        Equiv.Perm.permMatrix ℂ (finRotate n).symm‖
        ≤ ‖Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) = 0 then 0 else 1)‖ *
            ‖Equiv.Perm.permMatrix ℂ (finRotate n).symm‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * 1 := by
      gcongr
      · rw [Matrix.l2_opNorm_diagonal]
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        split_ifs <;> simp
      · exact Matrix.permMatrix_l2_opNorm_le _
    _ = 1 := one_mul 1

/-- The weighted upper shift whose nonzero weights are `1, ..., n-1`. -/
def scalarWeightedUpperShift (n : ℕ) : CStarMatrix (Fin n) (Fin n) ℂ :=
  CStarMatrix.ofMatrix
    (Matrix.diagonal (fun i : Fin n ↦
        if (i : ℕ) + 1 < n then (((i : ℕ) + 1 : ℕ) : ℂ) else 0) *
      Equiv.Perm.permMatrix ℂ (finRotate n))

@[simp]
theorem scalarWeightedUpperShift_apply (n : ℕ) (i j : Fin n) :
    scalarWeightedUpperShift n i j =
      if (i : ℕ) + 1 = (j : ℕ) then (((i : ℕ) + 1 : ℕ) : ℂ) else 0 := by
  rw [scalarWeightedUpperShift]
  change (Matrix.diagonal (fun i : Fin n ↦
      if (i : ℕ) + 1 < n then (((i : ℕ) + 1 : ℕ) : ℂ) else 0) *
    Equiv.Perm.permMatrix ℂ (finRotate n)) i j = _
  rw [Matrix.diagonal_mul]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]
  by_cases hi : (i : ℕ) + 1 < n
  · have hrot : (finRotate n i : ℕ) = (i : ℕ) + 1 := by
      cases n with
      | zero => omega
      | succ m =>
          apply coe_finRotate_of_ne_last
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          omega
    simp only [hi, ite_true]
    have hiff : (finRotate n i = j) ↔ (i : ℕ) + 1 = (j : ℕ) := by
      rw [Fin.ext_iff, hrot]
    simp only [hiff]
    simp
  · have hj : ¬(i : ℕ) + 1 = (j : ℕ) := by omega
    simp [hi, hj]

/-- The weighted upper shift has norm at most `n`. -/
theorem norm_scalarWeightedUpperShift_le (n : ℕ) :
    ‖scalarWeightedUpperShift n‖ ≤ n := by
  rw [scalarWeightedUpperShift, norm_cstarMatrix_ofMatrix_complex]
  calc
    ‖Matrix.diagonal (fun i : Fin n ↦
          if (i : ℕ) + 1 < n then (((i : ℕ) + 1 : ℕ) : ℂ) else 0) *
        Equiv.Perm.permMatrix ℂ (finRotate n)‖
        ≤ ‖Matrix.diagonal (fun i : Fin n ↦
            if (i : ℕ) + 1 < n then (((i : ℕ) + 1 : ℕ) : ℂ) else 0)‖ *
            ‖Equiv.Perm.permMatrix ℂ (finRotate n)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ n * 1 := by
      gcongr
      · rw [Matrix.l2_opNorm_diagonal]
        rw [pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ n)]
        intro i
        split_ifs with hi
        · rw [Complex.norm_natCast]
          exact_mod_cast Nat.le_of_lt hi
        · simp
      · exact Matrix.permMatrix_l2_opNorm_le _
    _ = n := mul_one _

/-- A coarse but dimension-explicit estimate by the sum of entry norms. -/
theorem norm_cstarMatrix_le_sum_entry_norm {m n : Type*} [Fintype m] [Fintype n]
    (M : CStarMatrix m n A) :
    ‖M‖ ≤ ∑ j : n, ∑ i : m, ‖M i j‖ := by
  rw [norm_def]
  refine (toCLM M).opNorm_le_bound (by positivity) fun v ↦ ?_
  simp only [toCLM_apply_eq_sum, Finset.sum_mul]
  apply pi_norm_le_sum_norm _ |>.trans
  gcongr with i _
  apply norm_sum_le _ _ |>.trans
  gcongr with j _
  apply norm_mul_le _ _ |>.trans
  rw [mul_comm]
  gcongr
  exact norm_apply_le_norm v j

/-- A matrix supported in one column has norm bounded by the sum of the
norms in that column. -/
theorem norm_cstarMatrix_le_sum_column_norm {n : ℕ} (j₀ : Fin n)
    (M : CStarMatrix (Fin n) (Fin n) A)
    (hM : ∀ i j, j ≠ j₀ → M i j = 0) :
    ‖M‖ ≤ ∑ i, ‖M i j₀‖ := by
  calc
    ‖M‖ ≤ ∑ j : Fin n, ∑ i : Fin n, ‖M i j‖ :=
      norm_cstarMatrix_le_sum_entry_norm M
    _ = ∑ i, ‖M i j₀‖ := by
      rw [Finset.sum_eq_single j₀]
      · intro j _ hj
        simp [hM _ j hj]
      · simp

/-- The final coordinate of `Fin n`, with positivity supplied explicitly. -/
def lastIndex (n : ℕ) (hn : 0 < n) : Fin n := ⟨n - 1, by omega⟩

@[simp]
theorem lastIndex_val (n : ℕ) (hn : 0 < n) : (lastIndex n hn : ℕ) = n - 1 := rfl

/-- A matrix supported in its final column. -/
def lastColumn {n : ℕ} (hn : 0 < n) (a : Fin n → A) :
    CStarMatrix (Fin n) (Fin n) A :=
  CStarMatrix.ofMatrix fun i j ↦ if j = lastIndex n hn then a i else 0

omit [PartialOrder A] [StarOrderedRing A] in
@[simp]
theorem lastColumn_apply {n : ℕ} (hn : 0 < n) (a : Fin n → A) (i j : Fin n) :
    lastColumn hn a i j = if j = lastIndex n hn then a i else 0 := rfl

theorem norm_lastColumn_le {n : ℕ} (hn : 0 < n) (a : Fin n → A) :
    ‖lastColumn hn a‖ ≤ ∑ i, ‖a i‖ := by
  calc
    ‖lastColumn hn a‖ ≤ ∑ i, ‖lastColumn hn a i (lastIndex n hn)‖ := by
      apply norm_cstarMatrix_le_sum_column_norm (lastIndex n hn)
      intro i j hj
      change (if j = lastIndex n hn then a i else 0) = 0
      simp [hj]
    _ = ∑ i, ‖a i‖ := by simp

theorem norm_lastColumn_le_card_mul {n : ℕ} (hn : 0 < n) (a : Fin n → A) :
    ‖lastColumn hn a‖ ≤ n * ‖a‖ := by
  calc
    ‖lastColumn hn a‖ ≤ ∑ i, ‖a i‖ := norm_lastColumn_le hn a
    _ ≤ ∑ _i : Fin n, ‖a‖ := by
      gcongr with i
      exact norm_le_pi_norm a i
    _ = n * ‖a‖ := by simp

/-- The lower shift with constant coefficient `a`. -/
def lowerShiftWith {n : ℕ} (a : A) : CStarMatrix (Fin n) (Fin n) A :=
  scalarCStarMatrixHom (A := A) (scalarLowerShift n) * cstarDiagonal a

@[simp]
theorem lowerShiftWith_apply {n : ℕ} (a : A) (i j : Fin n) :
    lowerShiftWith (n := n) a i j =
      if (j : ℕ) + 1 = (i : ℕ) then a else 0 := by
  rw [lowerShiftWith, CStarMatrix.mul_apply]
  simp only [cstarDiagonal_apply]
  rw [Finset.sum_eq_single j]
  · rw [scalarCStarMatrixHom_apply, scalarLowerShift_apply]
    split_ifs <;> simp_all
  · intro k _ hkj
    simp [hkj]
  · simp

theorem norm_lowerShiftWith_le [Nontrivial A] {n : ℕ} (hn : 0 < n) (a : A) :
    ‖lowerShiftWith (n := n) a‖ ≤ ‖a‖ := by
  let : Nonempty (Fin n) := ⟨lastIndex n hn⟩
  calc
    ‖lowerShiftWith (n := n) a‖ ≤
        ‖scalarCStarMatrixHom (A := A) (scalarLowerShift n)‖ *
          ‖cstarDiagonal (κ := Fin n) a‖ := norm_mul_le _ _
    _ = ‖scalarLowerShift n‖ * ‖a‖ := by
      rw [norm_scalarCStarMatrixHom, norm_cstarDiagonal]
    _ ≤ 1 * ‖a‖ := by
      gcongr
      exact norm_scalarLowerShift_le n
    _ = ‖a‖ := one_mul _

/-- The weighted upper shift, amplified from scalars to `A`. -/
def weightedUpperShift (n : ℕ) : CStarMatrix (Fin n) (Fin n) A :=
  scalarCStarMatrixHom (A := A) (scalarWeightedUpperShift n)

@[simp]
theorem weightedUpperShift_apply (n : ℕ) (i j : Fin n) :
    weightedUpperShift (A := A) n i j =
      if (i : ℕ) + 1 = (j : ℕ) then
        (((i : ℕ) + 1 : ℕ) : ℂ) • (1 : A) else 0 := by
  rw [weightedUpperShift, scalarCStarMatrixHom_apply,
    scalarWeightedUpperShift_apply]
  split_ifs <;> simp [Algebra.algebraMap_eq_smul_one]

theorem norm_weightedUpperShift_le [Nontrivial A] (n : ℕ) :
    ‖weightedUpperShift (A := A) n‖ ≤ n := by
  rw [weightedUpperShift, norm_scalarCStarMatrixHom]
  exact norm_scalarWeightedUpperShift_le n

/-- The matrix `X` from equation (2.1), in zero-based coordinates. -/
def templateX {n : ℕ} (hn : 0 < n) (δ : ℝ) (b : XVector n A) :
    CStarMatrix (Fin n) (Fin n) A :=
  lowerShiftWith (n := n) (1 : A) + (δ : ℂ) • lastColumn hn b

@[simp]
theorem templateX_apply {n : ℕ} (hn : 0 < n) (δ : ℝ) (b : XVector n A)
    (i j : Fin n) :
    templateX hn δ b i j =
      (if (j : ℕ) + 1 = (i : ℕ) then 1 else 0) +
        (δ : ℂ) • (if j = lastIndex n hn then b i else 0) := by
  rw [templateX, CStarMatrix.add_apply, lowerShiftWith_apply,
    CStarMatrix.smul_apply, lastColumn_apply]

/-- The matrix `D` from equation (2.2), in zero-based coordinates. -/
def templateD {n : ℕ} (hn : 0 < n) (δ : ℝ) (u v : A) (b : XVector n A) :
    CStarMatrix (Fin n) (Fin n) A :=
  ((δ : ℂ)⁻¹) • lowerShiftWith (n := n) u +
    ((δ : ℂ)⁻¹) • cstarDiagonal (κ := Fin n) v +
    weightedUpperShift (A := A) n +
    lastColumn hn (fun i ↦ b i * u)

@[simp]
theorem templateD_apply {n : ℕ} (hn : 0 < n) (δ : ℝ) (u v : A)
    (b : XVector n A) (i j : Fin n) :
    templateD hn δ u v b i j =
      ((δ : ℂ)⁻¹) • (if (j : ℕ) + 1 = (i : ℕ) then u else 0) +
      ((δ : ℂ)⁻¹) • (if i = j then v else 0) +
      (if (i : ℕ) + 1 = (j : ℕ) then
        (((i : ℕ) + 1 : ℕ) : ℂ) • (1 : A) else 0) +
      (if j = lastIndex n hn then b i * u else 0) := by
  simp [templateD]

theorem norm_templateX_le [Nontrivial A] {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (b : XVector n A) :
    ‖templateX hn δ b‖ ≤ 1 + |δ| * (n * ‖b‖) := by
  calc
    ‖templateX hn δ b‖ ≤ ‖lowerShiftWith (n := n) (1 : A)‖ +
        ‖(δ : ℂ) • lastColumn hn b‖ := norm_add_le _ _
    _ ≤ 1 + |δ| * (n * ‖b‖) := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      · simpa using norm_lowerShiftWith_le (A := A) hn (1 : A)
      · exact norm_lastColumn_le_card_mul hn b

theorem norm_templateD_le [Nontrivial A] {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (u v : A) (b : XVector n A) :
    ‖templateD hn δ u v b‖ ≤
      ‖(δ : ℂ)⁻¹‖ * ‖u‖ + ‖(δ : ℂ)⁻¹‖ * ‖v‖ + n +
        n * ‖b‖ * ‖u‖ := by
  let : Nonempty (Fin n) := ⟨lastIndex n hn⟩
  calc
    ‖templateD hn δ u v b‖ ≤
        ‖((δ : ℂ)⁻¹) • lowerShiftWith (n := n) u‖ +
          ‖((δ : ℂ)⁻¹) • cstarDiagonal (κ := Fin n) v‖ +
          ‖weightedUpperShift (A := A) n‖ +
          ‖lastColumn hn (fun i ↦ b i * u)‖ := by
            unfold templateD
            calc
              ‖_ + _ + _ + _‖ ≤ ‖_ + _ + _‖ + ‖_‖ := norm_add_le _ _
              _ ≤ (‖_ + _‖ + ‖_‖) + ‖_‖ := by gcongr; exact norm_add_le _ _
              _ ≤ ((‖_‖ + ‖_‖) + ‖_‖) + ‖_‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖(δ : ℂ)⁻¹‖ * ‖u‖ + ‖(δ : ℂ)⁻¹‖ * ‖v‖ + n +
        n * ‖b‖ * ‖u‖ := by
      rw [norm_smul, norm_smul, norm_cstarDiagonal]
      gcongr
      · exact norm_lowerShiftWith_le (A := A) hn u
      · exact norm_weightedUpperShift_le (A := A) n
      · calc
          ‖lastColumn hn (fun i ↦ b i * u)‖ ≤ ∑ i, ‖b i * u‖ :=
            norm_lastColumn_le hn _
          _ ≤ ∑ _i : Fin n, ‖b‖ * ‖u‖ := by
            gcongr with i
            exact (norm_mul_le _ _).trans <|
              mul_le_mul_of_nonneg_right (norm_le_pi_norm b i) (norm_nonneg _)
          _ = n * ‖b‖ * ‖u‖ := by simp [mul_assoc]

/-! ## Algebra of the shift and final-column pieces -/

theorem mul_lowerShiftWith_one_apply {n : ℕ}
    (M : CStarMatrix (Fin n) (Fin n) A) (i j : Fin n) :
    (M * lowerShiftWith (n := n) (1 : A)) i j =
      if hj : (j : ℕ) + 1 < n then M i ⟨(j : ℕ) + 1, hj⟩ else 0 := by
  rw [CStarMatrix.mul_apply]
  by_cases hj : (j : ℕ) + 1 < n
  · simp only [hj, ↓reduceDIte]
    let k : Fin n := ⟨(j : ℕ) + 1, hj⟩
    rw [Finset.sum_eq_single k]
    · simp [lowerShiftWith_apply, k]
    · intro l _ hl
      have hne : ¬(j : ℕ) + 1 = (l : ℕ) := by
        intro h
        apply hl
        apply Fin.ext
        simpa [k] using h.symm
      simp [lowerShiftWith_apply, hne]
    · simp
  · simp only [hj, ↓reduceDIte]
    apply Finset.sum_eq_zero
    intro k _
    have hne : ¬(j : ℕ) + 1 = (k : ℕ) := by
      intro h
      apply hj
      simp [h]
    simp [lowerShiftWith_apply, hne]

theorem lowerShiftWith_one_mul_apply {n : ℕ}
    (M : CStarMatrix (Fin n) (Fin n) A) (i j : Fin n) :
    (lowerShiftWith (n := n) (1 : A) * M) i j =
      if hi : 0 < (i : ℕ) then M ⟨(i : ℕ) - 1, by omega⟩ j else 0 := by
  rw [CStarMatrix.mul_apply]
  by_cases hi : 0 < (i : ℕ)
  · simp only [hi, ↓reduceDIte]
    let k : Fin n := ⟨(i : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single k]
    · have hik : (k : ℕ) + 1 = (i : ℕ) := by simp [k]; omega
      simp only [lowerShiftWith_apply, hik, ite_true, one_mul]
      congr 2
    · intro l _ hl
      have hne : ¬(l : ℕ) + 1 = (i : ℕ) := by
        intro h
        apply hl
        apply Fin.ext
        simpa [k] using (by omega : (l : ℕ) = (i : ℕ) - 1)
      simp [lowerShiftWith_apply, hne]
    · simp
  · simp only [hi, ↓reduceDIte]
    apply Finset.sum_eq_zero
    intro k _
    have hne : ¬(k : ℕ) + 1 = (i : ℕ) := by omega
    simp [lowerShiftWith_apply, hne]

omit [PartialOrder A] [StarOrderedRing A] in
theorem mul_lastColumn_apply {n : ℕ} (hn : 0 < n)
    (M : CStarMatrix (Fin n) (Fin n) A) (a : Fin n → A) (i j : Fin n) :
    (M * lastColumn hn a) i j =
      if j = lastIndex n hn then ∑ k, M i k * a k else 0 := by
  rw [CStarMatrix.mul_apply]
  by_cases hj : j = lastIndex n hn
  · subst j
    simp [lastColumn_apply]
  · simp [lastColumn_apply, hj]

omit [PartialOrder A] [StarOrderedRing A] in
theorem lastColumn_mul_apply {n : ℕ} (hn : 0 < n)
    (a : Fin n → A) (M : CStarMatrix (Fin n) (Fin n) A) (i j : Fin n) :
    (lastColumn hn a * M) i j = a i * M (lastIndex n hn) j := by
  rw [CStarMatrix.mul_apply]
  rw [Finset.sum_eq_single (lastIndex n hn)]
  · simp [lastColumn_apply]
  · intro k _ hk
    simp [lastColumn_apply, hk]
  · simp

/-- The preceding coordinate, extended by zero at the first row. -/
def previousValue {n : ℕ} (b : Fin n → A) (i : Fin n) : A :=
  if hi : 0 < (i : ℕ) then b ⟨(i : ℕ) - 1, by omega⟩ else 0

/-- The weighted following coordinate, extended by zero at the final row. -/
def nextWeightedValue {n : ℕ} (b : Fin n → A) (i : Fin n) : A :=
  if hi : (i : ℕ) + 1 < n then
    (((i : ℕ) + 1 : ℕ) : ℂ) • b ⟨(i : ℕ) + 1, hi⟩
  else 0

theorem lowerShiftWith_mul_lastColumn_apply {n : ℕ} (hn : 0 < n)
    (u : A) (b : Fin n → A) (i j : Fin n) :
    (lowerShiftWith (n := n) u * lastColumn hn b) i j =
      if j = lastIndex n hn then u * previousValue b i else 0 := by
  rw [mul_lastColumn_apply]
  by_cases hj : j = lastIndex n hn
  · subst j
    simp only [↓reduceIte]
    by_cases hi : 0 < (i : ℕ)
    · rw [previousValue]; simp only [hi, ↓reduceDIte]
      let k : Fin n := ⟨(i : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single k]
      · have hik : (k : ℕ) + 1 = (i : ℕ) := by simp [k]; omega
        simp only [lowerShiftWith_apply, hik, ite_true]
        congr 2
      · intro l _ hl
        have hne : ¬(l : ℕ) + 1 = (i : ℕ) := by
          intro h
          apply hl
          apply Fin.ext
          simpa [k] using (by omega : (l : ℕ) = (i : ℕ) - 1)
        simp [lowerShiftWith_apply, hne]
      · simp
    · rw [previousValue]; simp only [hi, ↓reduceDIte]
      simp only [mul_zero]
      apply Finset.sum_eq_zero
      intro k _
      have hne : ¬(k : ℕ) + 1 = (i : ℕ) := by omega
      simp [lowerShiftWith_apply, hne]
  · simp [hj]

theorem lowerShiftWith_commutes_one {n : ℕ} (u : A) :
    lowerShiftWith (n := n) u * lowerShiftWith (n := n) (1 : A) =
      lowerShiftWith (n := n) (1 : A) * lowerShiftWith (n := n) u := by
  ext i j
  rw [mul_lowerShiftWith_one_apply, lowerShiftWith_one_mul_apply]
  split_ifs with h₁ h₂
  all_goals simp only [lowerShiftWith_apply]
  all_goals split_ifs
  all_goals first | rfl | (exfalso; omega)

theorem cstarDiagonal_commutes_lowerShiftWith_one {n : ℕ} (v : A) :
    cstarDiagonal (κ := Fin n) v * lowerShiftWith (n := n) (1 : A) =
      lowerShiftWith (n := n) (1 : A) * cstarDiagonal (κ := Fin n) v := by
  ext i j
  rw [mul_lowerShiftWith_one_apply, lowerShiftWith_one_mul_apply]
  split_ifs with h₁ h₂
  all_goals simp only [cstarDiagonal_apply]
  all_goals split_ifs <;> simp_all [Fin.ext_iff]
  all_goals omega

omit [PartialOrder A] [StarOrderedRing A] in
theorem cstarDiagonal_mul_lastColumn {n : ℕ} (hn : 0 < n)
    (v : A) (b : Fin n → A) :
    cstarDiagonal (κ := Fin n) v * lastColumn hn b =
      lastColumn hn (fun i ↦ v * b i) := by
  ext i j
  rw [mul_lastColumn_apply]
  by_cases hj : j = lastIndex n hn
  · simp only [hj, ↓reduceIte, lastColumn_apply]
    rw [Finset.sum_eq_single i]
    · simp [cstarDiagonal_apply]
    · intro k _ hki
      simp [cstarDiagonal_apply, Ne.symm hki]
    · simp
  · simp only [hj, ↓reduceIte, lastColumn_apply]

omit [PartialOrder A] [StarOrderedRing A] in
theorem lastColumn_mul_cstarDiagonal {n : ℕ} (hn : 0 < n)
    (b : Fin n → A) (v : A) :
    lastColumn hn b * cstarDiagonal (κ := Fin n) v =
      lastColumn hn (fun i ↦ b i * v) := by
  ext i j
  rw [lastColumn_mul_apply, cstarDiagonal_apply, lastColumn_apply]
  by_cases hj : j = lastIndex n hn
  · subst j
    simp
  · simp [hj, Ne.symm hj]

theorem weightedUpperShift_mul_lastColumn {n : ℕ} (hn : 0 < n)
    (b : Fin n → A) :
    weightedUpperShift (A := A) n * lastColumn hn b =
      lastColumn hn (nextWeightedValue b) := by
  ext i j
  rw [mul_lastColumn_apply]
  by_cases hj : j = lastIndex n hn
  · simp only [hj, ↓reduceIte, lastColumn_apply]
    by_cases hi : (i : ℕ) + 1 < n
    · rw [nextWeightedValue]; simp only [hi, ↓reduceDIte]
      let k : Fin n := ⟨(i : ℕ) + 1, hi⟩
      rw [Finset.sum_eq_single k]
      · simp [weightedUpperShift_apply, k]
      · intro l _ hl
        have hne : ¬(i : ℕ) + 1 = (l : ℕ) := by
          intro h
          apply hl
          apply Fin.ext
          simpa [k] using h.symm
        simp [weightedUpperShift_apply, hne]
      · simp
    · rw [nextWeightedValue]; simp only [hi, ↓reduceDIte]
      apply Finset.sum_eq_zero
      intro k _
      have hne : ¬(i : ℕ) + 1 = (k : ℕ) := by
        intro h
        apply hi
        simp [h]
      simp [weightedUpperShift_apply, hne]
  · simp only [hj, ↓reduceIte, lastColumn_apply]

theorem lastColumn_mul_weightedUpperShift {n : ℕ} (hn : 0 < n)
    (b : Fin n → A) :
    lastColumn hn b * weightedUpperShift (A := A) n = 0 := by
  ext i j
  rw [lastColumn_mul_apply, weightedUpperShift_apply]
  have hne : ¬((lastIndex n hn : Fin n) : ℕ) + 1 = (j : ℕ) := by
    simp [lastIndex]
    omega
  simp only [hne, ↓reduceIte]
  simp

theorem weightedUpperShift_commutator_lowerShift {n : ℕ} (hn : 0 < n)
    (hn2 : 2 ≤ n) :
    weightedUpperShift (A := A) n * lowerShiftWith (n := n) (1 : A) -
        lowerShiftWith (n := n) (1 : A) * weightedUpperShift (A := A) n =
      1 - lastColumn hn (fun i ↦
        if i = lastIndex n hn then (n : ℂ) • (1 : A) else 0) := by
  ext i j
  rw [CStarMatrix.sub_apply, mul_lowerShiftWith_one_apply,
    lowerShiftWith_one_mul_apply, CStarMatrix.sub_apply,
    CStarMatrix.one_apply, lastColumn_apply]
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  all_goals try simp only [weightedUpperShift_apply]
  all_goals try split_ifs
  all_goals simp_all [Fin.ext_iff]
  all_goals
    try { exfalso; omega }
  all_goals module

theorem shift_lastColumn_combination {n : ℕ} (hn : 0 < n)
    (u : A) (b : Fin n → A) :
    lowerShiftWith (n := n) u * lastColumn hn b -
        lastColumn hn b * lowerShiftWith (n := n) u +
        lastColumn hn (fun i ↦ b i * u) * lowerShiftWith (n := n) (1 : A) -
        lowerShiftWith (n := n) (1 : A) * lastColumn hn (fun i ↦ b i * u) =
      lastColumn hn (fun i ↦ commutator u (previousValue b i)) := by
  ext i j
  rw [CStarMatrix.sub_apply, CStarMatrix.add_apply, CStarMatrix.sub_apply,
    lowerShiftWith_mul_lastColumn_apply, lastColumn_mul_apply,
    lastColumn_mul_apply, lowerShiftWith_mul_lastColumn_apply, lastColumn_apply]
  by_cases hj : j = lastIndex n hn
  · subst j
    have hlast : ¬((lastIndex n hn : Fin n) : ℕ) + 1 =
        (lastIndex n hn : ℕ) := by omega
    have hprev : previousValue (fun i ↦ b i * u) i = previousValue b i * u := by
      unfold previousValue
      split_ifs <;> simp
    rw [hprev]
    simp [lowerShiftWith_apply, commutator]
  · simp [hj, lowerShiftWith_apply]
    split_ifs <;> simp_all

omit [PartialOrder A] [StarOrderedRing A] in
theorem diagonal_lastColumn_commutator {n : ℕ} (hn : 0 < n)
    (v : A) (b : Fin n → A) :
    cstarDiagonal (κ := Fin n) v * lastColumn hn b -
        lastColumn hn b * cstarDiagonal (κ := Fin n) v =
      lastColumn hn (fun i ↦ commutator v (b i)) := by
  rw [cstarDiagonal_mul_lastColumn, lastColumn_mul_cstarDiagonal]
  ext i j
  by_cases hj : j = lastIndex n hn
  · subst j
    simp [commutator, lastColumn_apply]
  · simp [commutator, lastColumn_apply, hj]

theorem weighted_lastColumn_commutator {n : ℕ} (hn : 0 < n)
    (b : Fin n → A) :
    weightedUpperShift (A := A) n * lastColumn hn b -
        lastColumn hn b * weightedUpperShift (A := A) n =
      lastColumn hn (nextWeightedValue b) := by
  rw [weightedUpperShift_mul_lastColumn, lastColumn_mul_weightedUpperShift, sub_zero]

omit [PartialOrder A] [StarOrderedRing A] in
theorem lastColumn_mul_lastColumn {n : ℕ} (hn : 0 < n)
    (a b : Fin n → A) :
    lastColumn hn a * lastColumn hn b =
      lastColumn hn (fun i ↦ a i * b (lastIndex n hn)) := by
  ext i j
  rw [lastColumn_mul_apply, lastColumn_apply, lastColumn_apply]
  split_ifs <;> simp

omit [PartialOrder A] [StarOrderedRing A] in
theorem nonlinear_lastColumn_commutator {n : ℕ} (hn : 0 < n)
    (u : A) (b : Fin n → A) :
    lastColumn hn (fun i ↦ b i * u) * lastColumn hn b -
        lastColumn hn b * lastColumn hn (fun i ↦ b i * u) =
      lastColumn hn (fun i ↦ b i * commutator u (b (lastIndex n hn))) := by
  rw [lastColumn_mul_lastColumn, lastColumn_mul_lastColumn]
  ext i j
  simp [commutator, lastColumn_apply]
  split_ifs <;> noncomm_ring

/-- The final-column error in the finite matrix commutator. -/
def templateResidual {n : ℕ} (hn : 0 < n) (δ : ℝ) (u v : A)
    (b : Fin n → A) (i : Fin n) : A :=
  commutator v (b i) + commutator u (previousValue b i) +
    (δ : ℂ) • nextWeightedValue b i +
    (δ : ℂ) • (b i * commutator u (b (lastIndex n hn))) -
    (if i = lastIndex n hn then (n : ℂ) • (1 : A) else 0)

/-- Equation (2.3): the commutator of the finite template is the identity
plus one explicitly described final column. -/
theorem commutator_templateD_templateX {n : ℕ} (hn : 0 < n) (hn2 : 2 ≤ n)
    (δ : ℝ) (hδ : δ ≠ 0) (u v : A) (b : XVector n A) :
    commutator (templateD hn δ u v b) (templateX hn δ b) =
      1 + lastColumn hn (templateResidual hn δ u v b) := by
  let L := lowerShiftWith (n := n) (1 : A)
  let Lu := lowerShiftWith (n := n) u
  let V := cstarDiagonal (κ := Fin n) v
  let N := weightedUpperShift (A := A) n
  let Cb := lastColumn hn b
  let Cbu := lastColumn hn (fun i ↦ b i * u)
  have hδC : ((δ : ℂ)⁻¹) * (δ : ℂ) = 1 := by
    apply inv_mul_cancel₀
    exact_mod_cast hδ
  have hδC' : (δ : ℂ) * ((δ : ℂ)⁻¹) = 1 := by
    apply mul_inv_cancel₀
    exact_mod_cast hδ
  have hexpand :
      commutator (templateD hn δ u v b) (templateX hn δ b) =
        ((δ : ℂ)⁻¹) • (Lu * L - L * Lu) +
        ((δ : ℂ)⁻¹) • (V * L - L * V) +
        (Lu * Cb - Cb * Lu + Cbu * L - L * Cbu) +
        (V * Cb - Cb * V) +
        (N * L - L * N) +
        (δ : ℂ) • (N * Cb - Cb * N) +
        (δ : ℂ) • (Cbu * Cb - Cb * Cbu) := by
    dsimp [L, Lu, V, N, Cb, Cbu]
    unfold commutator templateD templateX
    simp only [CStarMatrix.add_mul, CStarMatrix.mul_add, CStarMatrix.smul_mul,
      CStarMatrix.mul_smul]
    match_scalars <;> simp [hδC, hδC']
  rw [hexpand]
  have hLu : Lu * L - L * Lu = 0 := by
    rw [lowerShiftWith_commutes_one, sub_self]
  have hV : V * L - L * V = 0 := by
    rw [cstarDiagonal_commutes_lowerShiftWith_one, sub_self]
  rw [hLu, hV]
  simp only [smul_zero, zero_add]
  rw [show Lu * Cb - Cb * Lu + Cbu * L - L * Cbu =
      lastColumn hn (fun i ↦ commutator u (previousValue b i)) by
        exact shift_lastColumn_combination hn u b]
  rw [show V * Cb - Cb * V =
      lastColumn hn (fun i ↦ commutator v (b i)) by
        exact diagonal_lastColumn_commutator hn v b]
  rw [show N * L - L * N =
      1 - lastColumn hn (fun i ↦
        if i = lastIndex n hn then (n : ℂ) • (1 : A) else 0) by
        exact weightedUpperShift_commutator_lowerShift hn hn2]
  rw [show N * Cb - Cb * N = lastColumn hn (nextWeightedValue b) by
    exact weighted_lastColumn_commutator hn b]
  rw [show Cbu * Cb - Cb * Cbu =
      lastColumn hn (fun i ↦ b i * commutator u (b (lastIndex n hn))) by
        exact nonlinear_lastColumn_commutator hn u b]
  ext i j
  simp only [CStarMatrix.add_apply, CStarMatrix.sub_apply, CStarMatrix.one_apply,
    CStarMatrix.smul_apply, lastColumn_apply]
  by_cases hj : j = lastIndex n hn
  · subst j
    simp [templateResidual]
    module
  · simp [hj]


/-- The diagonal weight used in Section 6. -/
def similarityWeight {n : ℕ} (μ : ℝ) (i : Fin n) : ℂ :=
  (μ : ℂ) ^ (n - 1 - (i : ℕ))

theorem similarityWeight_ne_zero {n : ℕ} {μ : ℝ} (hμ : μ ≠ 0) (i : Fin n) :
    similarityWeight μ i ≠ 0 := by
  unfold similarityWeight
  exact pow_ne_zero _ (by exact_mod_cast hμ)

/-- Entrywise description of conjugation by the diagonal weight matrix. -/
def matrixSimilarity {n : ℕ} (μ : ℝ) (M : CStarMatrix (Fin n) (Fin n) A) :
    CStarMatrix (Fin n) (Fin n) A :=
  CStarMatrix.ofMatrix fun i j ↦
    (similarityWeight μ i * (similarityWeight μ j)⁻¹) • M i j

omit [PartialOrder A] [StarOrderedRing A] in
@[simp]
theorem matrixSimilarity_apply {n : ℕ} (μ : ℝ)
    (M : CStarMatrix (Fin n) (Fin n) A) (i j : Fin n) :
    matrixSimilarity μ M i j =
      (similarityWeight μ i * (similarityWeight μ j)⁻¹) • M i j := rfl

omit [PartialOrder A] [StarOrderedRing A] in
theorem matrixSimilarity_add {n : ℕ} (μ : ℝ)
    (M N : CStarMatrix (Fin n) (Fin n) A) :
    matrixSimilarity μ (M + N) = matrixSimilarity μ M + matrixSimilarity μ N := by
  ext i j
  simp [matrixSimilarity_apply, smul_add]

omit [PartialOrder A] [StarOrderedRing A] in
theorem matrixSimilarity_sub {n : ℕ} (μ : ℝ)
    (M N : CStarMatrix (Fin n) (Fin n) A) :
    matrixSimilarity μ (M - N) = matrixSimilarity μ M - matrixSimilarity μ N := by
  ext i j
  simp [matrixSimilarity_apply, smul_sub]

omit [PartialOrder A] [StarOrderedRing A] in
theorem matrixSimilarity_smul {n : ℕ} (μ : ℝ) (c : ℂ)
    (M : CStarMatrix (Fin n) (Fin n) A) :
    matrixSimilarity μ (c • M) = c • matrixSimilarity μ M := by
  ext i j
  simp only [matrixSimilarity_apply, CStarMatrix.smul_apply, smul_smul]
  congr 1
  ring

omit [PartialOrder A] [StarOrderedRing A] in
theorem matrixSimilarity_one {n : ℕ} (_hn : 0 < n) (μ : ℝ) (hμ : μ ≠ 0) :
    matrixSimilarity (A := A) μ (1 : CStarMatrix (Fin n) (Fin n) A) = 1 := by
  ext i j
  rw [matrixSimilarity_apply, CStarMatrix.one_apply]
  by_cases hij : i = j
  · subst j
    simp only [↓reduceIte, mul_inv_cancel₀ (similarityWeight_ne_zero hμ i)]
    simp
  · simp [hij]

omit [PartialOrder A] [StarOrderedRing A] in
theorem matrixSimilarity_mul {n : ℕ} (μ : ℝ) (hμ : μ ≠ 0)
    (M N : CStarMatrix (Fin n) (Fin n) A) :
    matrixSimilarity μ (M * N) = matrixSimilarity μ M * matrixSimilarity μ N := by
  ext i j
  rw [matrixSimilarity_apply, CStarMatrix.mul_apply, CStarMatrix.mul_apply]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [matrixSimilarity_apply, matrixSimilarity_apply]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  rw [smul_smul]
  congr 1
  field_simp [similarityWeight_ne_zero hμ i,
    similarityWeight_ne_zero hμ j, similarityWeight_ne_zero hμ k]

theorem matrixSimilarity_lowerShiftWith {n : ℕ} (μ : ℝ) (hμ : μ ≠ 0)
    (a : A) :
    matrixSimilarity μ (lowerShiftWith (n := n) a) =
      ((μ : ℂ)⁻¹) • lowerShiftWith (n := n) a := by
  ext i j
  rw [matrixSimilarity_apply, CStarMatrix.smul_apply,
    lowerShiftWith_apply]
  by_cases hij : (j : ℕ) + 1 = (i : ℕ)
  · congr 1
    unfold similarityWeight
    have hexp : n - 1 - (j : ℕ) = n - 1 - (i : ℕ) + 1 := by omega
    rw [hexp, pow_succ]
    field_simp [show (μ : ℂ) ≠ 0 by exact_mod_cast hμ]
  · simp [hij]

omit [PartialOrder A] [StarOrderedRing A] in
theorem matrixSimilarity_cstarDiagonal {n : ℕ} (μ : ℝ) (hμ : μ ≠ 0)
    (a : A) :
    matrixSimilarity μ (cstarDiagonal (κ := Fin n) a) = cstarDiagonal a := by
  ext i j
  rw [matrixSimilarity_apply, cstarDiagonal_apply]
  by_cases hij : i = j
  · subst j
    rw [mul_inv_cancel₀ (similarityWeight_ne_zero hμ i)]
    simp
  · simp [hij]

theorem matrixSimilarity_weightedUpperShift {n : ℕ} (μ : ℝ) (hμ : μ ≠ 0) :
    matrixSimilarity μ (weightedUpperShift (A := A) n) =
      (μ : ℂ) • weightedUpperShift (A := A) n := by
  ext i j
  rw [matrixSimilarity_apply, CStarMatrix.smul_apply,
    weightedUpperShift_apply]
  by_cases hij : (i : ℕ) + 1 = (j : ℕ)
  · simp only [hij, ↓reduceIte]
    congr 1
    unfold similarityWeight
    have hexp : n - 1 - (i : ℕ) = n - 1 - (j : ℕ) + 1 := by omega
    rw [hexp, pow_succ]
    field_simp [show (μ : ℂ) ≠ 0 by exact_mod_cast hμ]
  · simp [hij]

omit [PartialOrder A] [StarOrderedRing A] in
theorem matrixSimilarity_lastColumn {n : ℕ} (hn : 0 < n) (μ : ℝ)
    (a : Fin n → A) :
    matrixSimilarity μ (lastColumn hn a) =
      lastColumn hn (fun i ↦ similarityWeight μ i • a i) := by
  ext i j
  rw [matrixSimilarity_apply, lastColumn_apply, lastColumn_apply]
  by_cases hj : j = lastIndex n hn
  · subst j
    simp only [↓reduceIte]
    have hw : similarityWeight μ (lastIndex n hn) = 1 := by
      unfold similarityWeight lastIndex
      simp
    rw [hw, inv_one, mul_one]
  · simp [hj]

theorem matrixSimilarity_templateX {n : ℕ} (hn : 0 < n)
    (μ : ℝ) (hμ : μ ≠ 0) (δ : ℝ) (b : XVector n A) :
    matrixSimilarity μ (templateX hn δ b) =
      ((μ : ℂ)⁻¹) • lowerShiftWith (n := n) (1 : A) +
        (δ : ℂ) • lastColumn hn (fun i ↦ similarityWeight μ i • b i) := by
  unfold templateX
  rw [matrixSimilarity_add, matrixSimilarity_lowerShiftWith μ hμ,
    matrixSimilarity_smul, matrixSimilarity_lastColumn]

theorem matrixSimilarity_templateD {n : ℕ} (hn : 0 < n)
    (μ : ℝ) (hμ : μ ≠ 0) (δ : ℝ) (u v : A) (b : XVector n A) :
    matrixSimilarity μ (templateD hn δ u v b) =
      ((δ : ℂ)⁻¹) • (((μ : ℂ)⁻¹) • lowerShiftWith (n := n) u) +
      ((δ : ℂ)⁻¹) • cstarDiagonal (κ := Fin n) v +
      (μ : ℂ) • weightedUpperShift (A := A) n +
      lastColumn hn (fun i ↦ similarityWeight μ i • (b i * u)) := by
  unfold templateD
  rw [matrixSimilarity_add, matrixSimilarity_add, matrixSimilarity_add,
    matrixSimilarity_smul, matrixSimilarity_smul,
    matrixSimilarity_lowerShiftWith μ hμ,
    matrixSimilarity_cstarDiagonal μ hμ,
    matrixSimilarity_weightedUpperShift μ hμ,
    matrixSimilarity_lastColumn]

end Template
/-- The finite analogue of the Cuntz relations. -/
structure IsCuntzFamily {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Ring A] [StarRing A] (s : ι → A) : Prop where
  star_mul_eq : ∀ i j, star (s i) * s j = if i = j then 1 else 0
  sum_range : ∑ i, s i * star (s i) = 1

namespace IsCuntzFamily

variable {ι A : Type*} [Fintype ι] [DecidableEq ι]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {s : ι → A} (h : IsCuntzFamily s)

/-- Collapse a matrix along a finite Cuntz family. -/
def collapse (_h : IsCuntzFamily s) (M : CStarMatrix ι ι A) : A :=
  ∑ i, ∑ j, s i * M i j * star (s j)

omit [PartialOrder A] [StarOrderedRing A] in
@[simp]
theorem star_mul_apply (h : IsCuntzFamily s) (i j : ι) :
    star (s i) * s j = if i = j then 1 else 0 :=
  IsCuntzFamily.star_mul_eq h i j

omit [PartialOrder A] [StarOrderedRing A] in
theorem corner_collapse (M : CStarMatrix ι ι A) (i j : ι) :
    star (s i) * h.collapse M * s j = M i j := by
  classical
  simp only [collapse, Finset.mul_sum, Finset.sum_mul]
  simp [IsCuntzFamily.star_mul_eq h, mul_assoc]
  calc
    ∑ x, star (s i) * (s x * M x j) =
        ∑ x, (star (s i) * s x) * M x j := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [mul_assoc]
    _ = M i j := by simp [IsCuntzFamily.star_mul_eq h]

omit [PartialOrder A] [StarOrderedRing A] in
theorem corner_ext (h : IsCuntzFamily s) {x y : A}
    (hxy : ∀ i j, star (s i) * x * s j = star (s i) * y * s j) : x = y := by
  calc
    x = (∑ i, s i * star (s i)) * x := by
      rw [IsCuntzFamily.sum_range h]
      simp
    _ = ∑ i, s i * (star (s i) * x) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      simp only [mul_assoc]
    _ = ∑ i, ∑ j, s i * (star (s i) * x * s j) * star (s j) := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        s i * (star (s i) * x) = s i * (star (s i) * x) * 1 := by simp
        _ = s i * (star (s i) * x) * (∑ j, s j * star (s j)) := by
          rw [IsCuntzFamily.sum_range h]
        _ = ∑ j, s i * (star (s i) * x * s j) * star (s j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          noncomm_ring
    _ = ∑ i, ∑ j, s i * (star (s i) * y * s j) * star (s j) := by
      simp_rw [hxy]
    _ = ∑ i, s i * (star (s i) * y) := by
      apply Finset.sum_congr rfl
      intro i _
      symm
      calc
        s i * (star (s i) * y) = s i * (star (s i) * y) * 1 := by simp
        _ = s i * (star (s i) * y) * (∑ j, s j * star (s j)) := by
          rw [IsCuntzFamily.sum_range h]
        _ = ∑ j, s i * (star (s i) * y * s j) * star (s j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          noncomm_ring
    _ = (∑ i, s i * star (s i)) * y := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      simp only [mul_assoc]
    _ = y := by rw [IsCuntzFamily.sum_range h]; simp

/-- The collapse map as a unital star-algebra homomorphism. -/
def collapseStarAlgHom : CStarMatrix ι ι A →⋆ₐ[ℂ] A where
  toFun := h.collapse
  map_zero' := by simp [collapse]
  map_one' := by
    classical
    simp [collapse, CStarMatrix.one_apply, IsCuntzFamily.sum_range h]
  map_add' M N := by
    simp [collapse, Finset.sum_add_distrib, mul_add, add_mul]
  map_mul' M N := by
    classical
    apply h.corner_ext
    intro i j
    rw [corner_collapse]
    simp only [CStarMatrix.mul_apply]
    calc
      ∑ k, M i k * N k j =
          ∑ k, (star (s i) * h.collapse M * s k) *
            (star (s k) * h.collapse N * s j) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [h.corner_collapse M i k, h.corner_collapse N k j]
      _ = star (s i) * h.collapse M *
          (∑ k, s k * star (s k)) * h.collapse N * s j := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        noncomm_ring
      _ = star (s i) * (h.collapse M * h.collapse N) * s j := by
        rw [IsCuntzFamily.sum_range h]
        noncomm_ring
  commutes' z := by
    classical
    apply h.corner_ext
    intro i j
    rw [corner_collapse]
    rw [CStarMatrix.algebraMap_apply]
    simp [IsCuntzFamily.star_mul_eq h, Algebra.algebraMap_eq_smul_one]
  map_star' M := by
    classical
    apply h.corner_ext
    intro i j
    rw [corner_collapse]
    rw [CStarMatrix.star_apply]
    calc
      star (M j i) = star (star (s j) * h.collapse M * s i) := by
        rw [h.corner_collapse M j i]
      _ = star (s i) * star (h.collapse M) * s j := by
        simp [star_mul, mul_assoc]

omit [PartialOrder A] [StarOrderedRing A] in
/-- A Cuntz collapse is injective because its matrix corners recover every entry. -/
theorem collapseStarAlgHom_injective : Function.Injective h.collapseStarAlgHom := by
  intro M N hMN
  change h.collapse M = h.collapse N at hMN
  ext i j
  rw [← h.corner_collapse M i j, ← h.corner_collapse N i j, hMN]

/-- Cuntz collapse preserves the C⋆ norm. -/
theorem norm_collapse (M : CStarMatrix ι ι A) : ‖h.collapse M‖ = ‖M‖ := by
  have hn := NonUnitalStarAlgHom.norm_map h.collapseStarAlgHom
    h.collapseStarAlgHom_injective M
  change ‖h.collapse M‖ = ‖M‖ at hn
  exact hn

end IsCuntzFamily

end Optim.Commutators
namespace Optim.Commutators

open Cardinal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

omit [CompleteSpace H] in
private theorem hilbertBasis_index_infinite {ι : Type*} (b : HilbertBasis ι ℂ H)
    (hH : ¬ Module.Finite ℂ H) : Infinite ι := by
  rw [← not_finite_iff_infinite]
  intro hfin
  let : Finite ι := hfin
  let : Fintype ι := Fintype.ofFinite ι
  exact hH (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)

section FiniteFamilies

private theorem infinite_fin_prod_equiv (n : ℕ) (hn : 0 < n)
    (ι : Type*) [Infinite ι] : Nonempty (Fin n × ι ≃ ι) := by
  rw [← Cardinal.eq, Cardinal.mk_prod]
  have hncard : (n : Cardinal) ≤ #ι :=
    (show (n : Cardinal) < ℵ₀ from Cardinal.natCast_lt_aleph0).le.trans
    (Cardinal.aleph0_le_mk ι)
  have hmul := Cardinal.mul_eq_right (Cardinal.aleph0_le_mk ι) hncard
    (by simpa using hn.ne')
  simpa using hmul

private def basisEmbedding {ι : Type*} (b : HilbertBasis ι ℂ H)
    {n : ℕ} (e : Fin n × ι ≃ ι) (i : Fin n) : H →ₗᵢ[ℂ] H :=
  let f : ι → ι := fun j ↦ e (i, j)
  let hf : Function.Injective f := fun _ _ h ↦ (Prod.mk.inj (e.injective h)).2
  ((b.orthonormal.comp f hf).orthogonalFamily.linearIsometry).comp
    b.repr.toLinearIsometry

private theorem basisEmbedding_apply_basis {ι : Type*} (b : HilbertBasis ι ℂ H)
    {n : ℕ} (e : Fin n × ι ≃ ι) (i : Fin n) (j : ι) :
    basisEmbedding b e i (b j) = b (e (i, j)) := by
  classical
  simp [basisEmbedding, HilbertBasis.repr_self,
    OrthogonalFamily.linearIsometry_apply_single,
    LinearIsometry.toSpanSingleton_apply]

private theorem adjoint_basisEmbedding_apply_basis {ι : Type*}
    (b : HilbertBasis ι ℂ H) {n : ℕ} (e : Fin n × ι ≃ ι)
    (i k : Fin n) (j : ι) :
    (basisEmbedding b e i).toContinuousLinearMap.adjoint (b (e (k, j))) =
      if i = k then b j else 0 := by
  classical
  by_cases hik : i = k
  · subst k
    simp only [↓reduceIte]
    apply b.repr.injective
    ext l
    rw [b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (basisEmbedding b e i (b l)) (b (e (i, j))) = _
    rw [basisEmbedding_apply_basis, (orthonormal_iff_ite.mp b.orthonormal)]
    simp only [e.injective.eq_iff, Prod.mk.injEq, true_and]
    change (if l = j then 1 else 0) = b.repr (b j) l
    rw [b.repr_self]
    simp [lp.single_apply, Pi.single_apply, eq_comm]
  · simp only [hik, ↓reduceIte]
    apply b.repr.injective
    ext l
    rw [b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (basisEmbedding b e i (b l)) (b (e (k, j))) = _
    rw [basisEmbedding_apply_basis, (orthonormal_iff_ite.mp b.orthonormal)]
    simp [e.injective.eq_iff, Prod.mk.injEq, hik]

private theorem basisEmbedding_cuntzFamily {ι : Type*}
    (b : HilbertBasis ι ℂ H) {n : ℕ} (e : Fin n × ι ≃ ι) :
    IsCuntzFamily (fun i ↦ (basisEmbedding b e i).toContinuousLinearMap) := by
  classical
  constructor
  · intro i k
    by_cases hik : i = k
    · subst k
      simp only [↓reduceIte, ContinuousLinearMap.star_eq_adjoint]
      exact LinearIsometry.adjoint_comp_self (basisEmbedding b e i)
    · simp only [hik, ↓reduceIte, ContinuousLinearMap.star_eq_adjoint]
      apply ContinuousLinearMap.ext_on
        (show Dense (Submodule.span ℂ (Set.range b) : Set H) by
          rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, b.dense_span]
          simp)
      rintro _ ⟨j, rfl⟩
      simp [basisEmbedding_apply_basis, adjoint_basisEmbedding_apply_basis, hik]
  · simp_rw [ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext_on
      (show Dense (Submodule.span ℂ (Set.range b) : Set H) by
        rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, b.dense_span]
        simp)
    rintro _ ⟨a, rfl⟩
    obtain ⟨⟨k, j⟩, rfl⟩ := e.surjective a
    simp only [sum_apply, mul_apply_eq_comp,
      adjoint_basisEmbedding_apply_basis]
    rw [Finset.sum_eq_single k]
    · simp [basisEmbedding_apply_basis]
    · intro i _ hik
      simp only [hik, ↓reduceIte]
      simp
    · simp

/-- An infinite-dimensional Hilbert space has a Cuntz family of every positive finite size. -/
theorem exists_cuntzFamily_fin (n : ℕ) (hn : 0 < n)
    (hH : ¬ Module.Finite ℂ H) :
    ∃ s : Fin n → (H →L[ℂ] H), IsCuntzFamily s := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  let : Infinite ι := hilbertBasis_index_infinite b hH
  let e : Fin n × ι ≃ ι := (infinite_fin_prod_equiv n hn ι).some
  exact ⟨fun i ↦ (basisEmbedding b e i).toContinuousLinearMap,
    basisEmbedding_cuntzFamily b e⟩

end FiniteFamilies

end Optim.Commutators
