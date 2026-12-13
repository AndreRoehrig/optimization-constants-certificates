/- Modified 2026 by André Röhrig for the 219-position construction. See NOTICE. -/
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

namespace Heilbronn.FrobeniusDigits

open scoped BigOperators

/-- Value, position, and sign of one option in Giraudin's Tables 1–2. -/
structure OptionData where
  value : Nat
  height : Nat
  sign : Int

/-- We put the shortest of Giraudin's three lists first, then change its
sign to offset the transposition. The two low digits therefore still
return a product of two alternating polynomials. -/
def D6₁ : List OptionData := [⟨0,1,-1⟩, ⟨1,2,-1⟩, ⟨2,0,1⟩]
def D6₂ : List OptionData := [⟨0,1,1⟩, ⟨0,3,1⟩, ⟨1,4,-1⟩, ⟨2,0,1⟩]
def D6₃ : List OptionData := [⟨0,3,-1⟩, ⟨0,1,1⟩, ⟨1,4,1⟩, ⟨2,0,1⟩]

/-- The top Frobenius factor is Petersen's monomial. Its three shifts are
chosen directly in the polynomial variable. Row three vanishes at zero.
In a determinant term with the control, the other two degrees sum to
at most 72 + 145 = 217. -/
def TopDigit₁ : List OptionData := [⟨2,0,1⟩]
def TopDigit₂ : List OptionData := [⟨1,38,6⟩]
def TopDigit₃ : List OptionData := [⟨0,1,-1⟩]

theorem top_total : ∀ (i : Fin TopDigit₁.length) (j : Fin TopDigit₂.length)
    (k : Fin TopDigit₃.length),
    TopDigit₁[i].height + TopDigit₂[j].height + TopDigit₃[k].height = 39 := by decide

theorem option_values_lt_three :
    (∀ i : Fin D6₁.length, D6₁[i].value < 3) ∧
    (∀ i : Fin D6₂.length, D6₂[i].value < 3) ∧
    (∀ i : Fin D6₃.length, D6₃[i].value < 3) ∧
    (∀ i : Fin TopDigit₁.length, TopDigit₁[i].value < 3) ∧
    (∀ i : Fin TopDigit₂.length, TopDigit₂[i].value < 3) ∧
    (∀ i : Fin TopDigit₃.length, TopDigit₃[i].value < 3) := by
  decide

def D6₁_label (i : Fin D6₁.length) : Fin 3 :=
  ⟨D6₁[i].value, option_values_lt_three.1 i⟩
def D6₂_label (i : Fin D6₂.length) : Fin 3 :=
  ⟨D6₂[i].value, option_values_lt_three.2.1 i⟩
def D6₃_label (i : Fin D6₃.length) : Fin 3 :=
  ⟨D6₃[i].value, option_values_lt_three.2.2.1 i⟩
def TopDigit₁_label (i : Fin TopDigit₁.length) : Fin 3 :=
  ⟨TopDigit₁[i].value, option_values_lt_three.2.2.2.1 i⟩
def TopDigit₂_label (i : Fin TopDigit₂.length) : Fin 3 :=
  ⟨TopDigit₂[i].value, option_values_lt_three.2.2.2.2.1 i⟩
def TopDigit₃_label (i : Fin TopDigit₃.length) : Fin 3 :=
  ⟨TopDigit₃[i].value, option_values_lt_three.2.2.2.2.2 i⟩

@[simp] theorem D6₁_label_val (i : Fin D6₁.length) : (D6₁_label i).val = D6₁[i].value := rfl
@[simp] theorem D6₂_label_val (i : Fin D6₂.length) : (D6₂_label i).val = D6₂[i].value := rfl
@[simp] theorem D6₃_label_val (i : Fin D6₃.length) : (D6₃_label i).val = D6₃[i].value := rfl
@[simp] theorem TopDigit₁_label_val (i : Fin TopDigit₁.length) : (TopDigit₁_label i).val = TopDigit₁[i].value := rfl
@[simp] theorem TopDigit₂_label_val (i : Fin TopDigit₂.length) : (TopDigit₂_label i).val = TopDigit₂[i].value := rfl
@[simp] theorem TopDigit₃_label_val (i : Fin TopDigit₃.length) : (TopDigit₃_label i).val = TopDigit₃[i].value := rfl

theorem sum_subtype_eq_sum_ite {A R : Type*} [Fintype A] [DecidableEq A]
    [AddCommMonoid R] (p : A → Prop) [DecidablePred p] (f : A → R) :
    (∑ a : {a : A // p a}, f a.1) = ∑ a, if p a then f a else 0 := by
  classical
  have h := Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (f := f) (p := p)
  have hs : Finset.subtype p Finset.univ = Finset.univ := by
    ext a
    simp
  calc
    (∑ a : {a : A // p a}, f a.1) =
        ∑ a ∈ Finset.subtype p Finset.univ, f a.1 := by simp [hs]
    _ = ∑ a ∈ Finset.univ with p a, f a := h
    _ = ∑ a, if p a then f a else 0 := by
      rw [Finset.sum_filter]

theorem sum_mul_grouped_by_label {A K R : Type*} [Fintype A] [Fintype K]
    [DecidableEq K] [CommSemiring R] (g : A → K) (f : A → R)
    (m : K → R) :
    ∑ a, f a * m (g a) =
      ∑ k, (∑ a : {a : A // g a = k}, f a.1) * m k := by
  classical
  calc
    ∑ a, f a * m (g a) =
        ∑ k, ∑ a : {a : A // g a = k}, f a.1 * m (g a.1) :=
      (Fintype.sum_fiberwise g (fun a => f a * m (g a))).symm
    _ = ∑ k, (∑ a : {a : A // g a = k}, f a.1) * m k := by
      apply Finset.sum_congr rfl
      intro k hk
      calc
        _ = ∑ a : {a : A // g a = k}, f a.1 * m k := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [a.2]
        _ = _ := by rw [Finset.sum_mul]

abbrev D6OptionTriple := Fin D6₁.length × Fin D6₂.length × Fin D6₃.length
abbrev D6LabelTriple := Fin 3 × Fin 3 × Fin 3

def D6_option_label (t : D6OptionTriple) : D6LabelTriple :=
  (D6₁_label t.1, D6₂_label t.2.1, D6₃_label t.2.2)

def D6_option_weight (t : D6OptionTriple) : ℤ :=
  if D6₁[t.1].height + D6₂[t.2.1].height + D6₃[t.2.2].height = 5 then
    (D6₁[t.1].sign : ℤ) * D6₂[t.2.1].sign * D6₃[t.2.2].sign
  else 0

def D6_fiber_coefficient {R : Type*} [CommRing R] (q : D6LabelTriple) : R :=
  ∑ t : {t : D6OptionTriple // D6_option_label t = q},
    Int.cast (D6_option_weight t.1)

@[simp] theorem D6_option_label_val (t : D6OptionTriple) :
    (D6_option_label t).1.val = D6₁[t.1].value ∧
    (D6_option_label t).2.1.val = D6₂[t.2.1].value ∧
    (D6_option_label t).2.2.val = D6₃[t.2.2].value := by
  simp [D6_option_label]

theorem D6_option_polynomial_grouped {R : Type*} [CommRing R]
    (X Y Z : R) :
    ∑ t : D6OptionTriple,
        Int.cast (D6_option_weight t) *
          X ^ (D6_option_label t).1.val *
          Y ^ (D6_option_label t).2.1.val *
          Z ^ (D6_option_label t).2.2.val =
      ∑ q : D6LabelTriple,
        D6_fiber_coefficient q * X ^ q.1.val * Y ^ q.2.1.val * Z ^ q.2.2.val := by
  simpa [D6_fiber_coefficient, mul_assoc] using
    (sum_mul_grouped_by_label D6_option_label
      (fun t => Int.cast (D6_option_weight t))
      (fun q : D6LabelTriple => X ^ q.1.val * Y ^ q.2.1.val * Z ^ q.2.2.val))

def vandermondeSign : Nat → Nat → Nat → Int
  | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => 1
  | 0, 2, 1 | 2, 1, 0 | 1, 0, 2 => -1
  | _, _, _ => 0

def vandermondeEval {R : Type*} [CommRing R] (X Y Z : R) : R :=
  ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
    (vandermondeSign a.val b.val c.val : R) * X ^ a.val * Y ^ b.val * Z ^ c.val

/-- The sign table is exactly the coefficient table of the source's
Vandermonde polynomial. -/
theorem vandermondeEval_eq {R : Type*} [CommRing R] (X Y Z : R) :
    vandermondeEval X Y Z = (Y - X) * (Z - X) * (Z - Y) := by
  simp [vandermondeEval, vandermondeSign, Fin.sum_univ_succ]
  ring

/-- Expand a product of three-index finite sums into independent digit
vectors. This is the finite distributive step in Giraudin's digit convolution. -/
theorem prod_sum_three_functions {I A R : Type*} [Fintype I] [Fintype A]
    [DecidableEq I] [CommSemiring R] (f : I → A → A → A → R) :
    ∏ i, ∑ a, ∑ b, ∑ c, f i a b c =
      ∑ av : I → A, ∑ bv : I → A, ∑ cv : I → A,
        ∏ i, f i (av i) (bv i) (cv i) := by
  classical
  simp only [Fintype.prod_sum]

theorem prod_sum_three_dependent_functions {I : Type*} [Fintype I]
    [DecidableEq I] {R : Type*} [CommSemiring R]
    (A B C : I → Type*) [(i : I) → Fintype (A i)]
    [(i : I) → Fintype (B i)] [(i : I) → Fintype (C i)]
    (f : (i : I) → A i → B i → C i → R) :
    ∏ i, ∑ a : A i, ∑ b : B i, ∑ c : C i, f i a b c =
      ∑ av : (i : I) → A i, ∑ bv : (i : I) → B i,
        ∑ cv : (i : I) → C i, ∏ i, f i (av i) (bv i) (cv i) := by
  classical
  simp only [Fintype.prod_sum]

/-- The three digitwise Vandermonde coefficient arrays convolve into the
product of the Vandermonde polynomials at each Frobenius position. -/
theorem digitwise_vandermonde_factorization {R : Type*} [CommRing R]
    (X Y Z : Fin 3 → R) :
    ∑ av : Fin 3 → Fin 3, ∑ bv : Fin 3 → Fin 3, ∑ cv : Fin 3 → Fin 3,
      ∏ t : Fin 3,
        ((vandermondeSign (av t).val (bv t).val (cv t).val : R) *
          (X t) ^ (av t).val * (Y t) ^ (bv t).val * (Z t) ^ (cv t).val) =
      ∏ t : Fin 3, vandermondeEval (X t) (Y t) (Z t) := by
  calc
    _ = ∏ t : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (vandermondeSign a.val b.val c.val : R) *
          (X t) ^ a.val * (Y t) ^ b.val * (Z t) ^ c.val :=
      (prod_sum_three_functions (I := Fin 3) (A := Fin 3) (R := R)
        (fun t a b c => (vandermondeSign a.val b.val c.val : R) *
          (X t) ^ a.val * (Y t) ^ b.val * (Z t) ^ c.val)).symm
    _ = ∏ t : Fin 3, vandermondeEval (X t) (Y t) (Z t) := by
      apply Finset.prod_congr rfl
      intro t ht
      rfl

def coeff (as bs cs : List OptionData) (target x y z : Nat) : Int :=
  ((as.flatMap fun a => bs.flatMap fun b => cs.map fun c =>
    if a.value = x ∧ b.value = y ∧ c.value = z ∧ a.height + b.height + c.height = target
    then a.sign * b.sign * c.sign else 0)).sum

theorem D6_coeff : ∀ x y z : Fin 3,
    coeff D6₁ D6₂ D6₃ 5 x y z = vandermondeSign x y z := by decide

/-- The same design identity with the option lists indexed by `Fin`, as in the
actual row-word encoding. -/
def indexedCoeff (as bs cs : List OptionData) (target x y z : ℕ) : ℤ :=
  ∑ i : Fin as.length, ∑ j : Fin bs.length, ∑ l : Fin cs.length,
    if as[i].value = x ∧ bs[j].value = y ∧ cs[l].value = z ∧
        as[i].height + bs[j].height + cs[l].height = target
    then as[i].sign * bs[j].sign * cs[l].sign else 0

theorem D6_fiber_coefficient_eq_indexedCoeff {R : Type*} [CommRing R]
    (q : D6LabelTriple) :
    D6_fiber_coefficient q =
      (indexedCoeff D6₁ D6₂ D6₃ 5 q.1.val q.2.1.val q.2.2.val : R) := by
  classical
  unfold D6_fiber_coefficient
  rw [sum_subtype_eq_sum_ite (p := fun t : D6OptionTriple => D6_option_label t = q)
    (f := fun t => Int.cast (D6_option_weight t))]
  simp only [indexedCoeff, D6_option_label, D6_option_weight, D6₁_label,
    D6₂_label, D6₃_label, Fin.ext_iff, Prod.ext_iff,
    Fintype.sum_prod_type, Int.cast_ite, Int.cast_mul]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  split_ifs <;> simp_all

theorem D6_indexed_coeff (x y z : Fin 3) :
    indexedCoeff D6₁ D6₂ D6₃ 5 x.val y.val z.val = vandermondeSign x y z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

theorem D6_fiber_coefficient_eq_vandermonde {R : Type*} [CommRing R]
    (q : D6LabelTriple) :
    D6_fiber_coefficient q =
      (vandermondeSign q.1.val q.2.1.val q.2.2.val : R) := by
  rw [D6_fiber_coefficient_eq_indexedCoeff]
  exact congrArg (fun n : ℤ => (n : R))
    (D6_indexed_coeff q.1 q.2.1 q.2.2)

theorem D6_option_polynomial_eq_vandermonde {R : Type*} [CommRing R]
    (X Y Z : R) :
    ∑ t : D6OptionTriple,
        (D6_option_weight t : R) * X ^ (D6_option_label t).1.val *
          Y ^ (D6_option_label t).2.1.val * Z ^ (D6_option_label t).2.2.val =
      vandermondeEval X Y Z := by
  rw [D6_option_polynomial_grouped]
  simp_rw [D6_fiber_coefficient_eq_vandermonde]
  simp [vandermondeEval, Fintype.sum_prod_type, mul_assoc]

abbrev TopDigitOptionTriple := Fin TopDigit₁.length × Fin TopDigit₂.length × Fin TopDigit₃.length
abbrev TopDigitLabelTriple := Fin 3 × Fin 3 × Fin 3

def TopDigit_option_label (t : TopDigitOptionTriple) : TopDigitLabelTriple :=
  (TopDigit₁_label t.1, TopDigit₂_label t.2.1, TopDigit₃_label t.2.2)

def TopDigit_option_weight (t : TopDigitOptionTriple) : ℤ :=
  if TopDigit₁[t.1].height + TopDigit₂[t.2.1].height + TopDigit₃[t.2.2].height = 39 then
    (TopDigit₁[t.1].sign : ℤ) * TopDigit₂[t.2.1].sign * TopDigit₃[t.2.2].sign
  else 0

theorem top_monomial {R : Type*} [CommRing R] (X Y Z : R) :
    (∑ t : TopDigitOptionTriple,
        (TopDigit_option_weight t : R) * X ^ (TopDigit_option_label t).1.val *
          Y ^ (TopDigit_option_label t).2.1.val * Z ^ (TopDigit_option_label t).2.2.val) =
      -6 * X ^ 2 * Y := by
  let t : TopDigitOptionTriple := (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)
  rw [Finset.sum_eq_single t]
  · have hw : TopDigit_option_weight t = -6 := by decide
    have hl : TopDigit_option_label t = (2, 1, 0) := by decide
    rw [hw, hl]
    norm_num
  · intro u _ hu
    have hz : ∀ v : TopDigitOptionTriple, v ≠ t → TopDigit_option_weight v = 0 := by decide
    simp [hz u hu]
  · simp

theorem source_three_digit_option_polynomial_product {R : Type*} [CommRing R]
    (X Y Z : Fin 3 → R) :
    (∑ t : D6OptionTriple,
        (D6_option_weight t : R) * (X 0) ^ (D6_option_label t).1.val *
          (Y 0) ^ (D6_option_label t).2.1.val * (Z 0) ^ (D6_option_label t).2.2.val) *
      (∑ t : D6OptionTriple,
        (D6_option_weight t : R) * (X 1) ^ (D6_option_label t).1.val *
          (Y 1) ^ (D6_option_label t).2.1.val * (Z 1) ^ (D6_option_label t).2.2.val) *
      (∑ t : TopDigitOptionTriple,
        (TopDigit_option_weight t : R) * (X 2) ^ (TopDigit_option_label t).1.val *
          (Y 2) ^ (TopDigit_option_label t).2.1.val * (Z 2) ^ (TopDigit_option_label t).2.2.val) =
      vandermondeEval (X 0) (Y 0) (Z 0) *
        vandermondeEval (X 1) (Y 1) (Z 1) *
        (-6 * (X 2)^2 * Y 2) := by
  rw [D6_option_polynomial_eq_vandermonde, D6_option_polynomial_eq_vandermonde,
    top_monomial]

theorem D6_height : ∀ (i : Fin D6₁.length) (j : Fin D6₂.length) (l : Fin D6₃.length),
    D6₁[i].height + D6₂[j].height + D6₃[l].height ≤ 10 := by decide

/-- The source design's uniform deviation estimate (D2), checked over
all choices of options. -/
theorem D6_height_deviation : ∀ (i : Fin D6₁.length) (j : Fin D6₂.length)
    (l : Fin D6₃.length),
    |(D6₁[i].height : ℤ) + D6₂[j].height + D6₃[l].height - 5| ≤ 5 := by decide

/-- Every option height in the D6 design is at most four (D3). -/
theorem D6_option_height_le_four :
    (∀ i : Fin D6₁.length, D6₁[i].height ≤ 4) ∧
    (∀ i : Fin D6₂.length, D6₂[i].height ≤ 4) ∧
    (∀ i : Fin D6₃.length, D6₃[i].height ≤ 4) := by decide

/-- Height-zero D6 options all carry the top label. -/
theorem D6_zero_height_label :
    (∀ i : Fin D6₁.length, D6₁[i].height = 0 → D6₁[i].value = 2) ∧
    (∀ i : Fin D6₂.length, D6₂[i].height = 0 → D6₂[i].value = 2) ∧
    (∀ i : Fin D6₃.length, D6₃[i].height = 0 → D6₃[i].value = 2) := by decide

/-- The top design's special control-column conditions (T2). -/
theorem TopDigit_control_conditions :
    (∀ i : Fin TopDigit₁.length, TopDigit₁[i].height = 0 → TopDigit₁[i].value = 2) ∧
    (∀ i : Fin TopDigit₂.length, 0 < TopDigit₂[i].height) ∧
    (∀ i : Fin TopDigit₃.length, 0 < TopDigit₃[i].height) := by decide

/-- Exact upper bounds on positions in the shifted rows. -/
theorem row1_position_bound (μ : Fin 3)
    (i₀ i₁ : Fin D6₁.length) (i₂ : Fin TopDigit₁.length) :
    μ.val + 5 * D6₁[i₀].height + 30 * D6₁[i₁].height +
      TopDigit₁[i₂].height ≤ 72 := by
  fin_cases μ <;> fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> decide

theorem row2_position_bound (ν : Fin 3)
    (i₀ i₁ : Fin D6₂.length) (i₂ : Fin TopDigit₂.length) :
    ν.val + 5 * D6₂[i₀].height + 30 * D6₂[i₁].height +
      TopDigit₂[i₂].height ≤ 180 := by
  fin_cases ν <;> fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> decide

theorem row3_position_bound (s : Fin 5)
    (i₀ i₁ : Fin D6₃.length) (i₂ : Fin TopDigit₃.length) :
    (4 - s.val) + 5 * D6₃[i₀].height + 30 * D6₃[i₁].height +
      TopDigit₃[i₂].height ≤ 145 := by
  fin_cases s <;> fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> decide

/-- At row-one position zero, every nonnegative mixed-radix contribution
vanishes; the corresponding three digit labels are therefore all 2. -/
theorem row1_zero_position (μ : Fin 3)
    (i₀ i₁ : Fin D6₁.length) (i₂ : Fin TopDigit₁.length)
    (hpos : μ.val + 5*D6₁[i₀].height + 30*D6₁[i₁].height +
      TopDigit₁[i₂].height = 0) :
    μ.val = 0 ∧ D6₁[i₀].height = 0 ∧ D6₁[i₁].height = 0 ∧
      TopDigit₁[i₂].height = 0 := by
  omega

theorem D6₁_height_zero_index (i : Fin D6₁.length)
    (h : D6₁[i].height = 0) : i.val = 2 := by
  fin_cases i <;> simp [D6₁] at h ⊢

theorem TopDigit₁_height_zero_index (i : Fin TopDigit₁.length)
    (_h : TopDigit₁[i].height = 0) : i.val = 0 := by
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)

theorem row1_zero_position_labels (μ : Fin 3)
    (i₀ i₁ : Fin D6₁.length) (i₂ : Fin TopDigit₁.length)
    (hpos : μ.val + 5*D6₁[i₀].height + 30*D6₁[i₁].height +
      TopDigit₁[i₂].height = 0) :
    μ.val = 0 ∧ i₀.val = 2 ∧ i₁.val = 2 ∧ i₂.val = 0 := by
  obtain ⟨hμ, h₀, h₁, h₂⟩ := row1_zero_position μ i₀ i₁ i₂ hpos
  exact ⟨hμ, D6₁_height_zero_index i₀ h₀,
    D6₁_height_zero_index i₁ h₁, TopDigit₁_height_zero_index i₂ h₂⟩

theorem row1_zero_position_sign (μ : Fin 3)
    (i₀ i₁ : Fin D6₁.length) (i₂ : Fin TopDigit₁.length)
    (hpos : μ.val + 5*D6₁[i₀].height + 30*D6₁[i₁].height +
      TopDigit₁[i₂].height = 0) :
    D6₁[i₀].sign * D6₁[i₁].sign * TopDigit₁[i₂].sign = 1 := by
  obtain ⟨_, h₀, h₁, h₂⟩ := row1_zero_position μ i₀ i₁ i₂ hpos
  have h₀' : i₀ = ⟨2, by decide⟩ := Fin.ext (D6₁_height_zero_index i₀ h₀)
  have h₁' : i₁ = ⟨2, by decide⟩ := Fin.ext (D6₁_height_zero_index i₁ h₁)
  have h₂' : i₂ = ⟨0, by decide⟩ := Fin.ext (TopDigit₁_height_zero_index i₂ h₂)
  subst i₀
  subst i₁
  subst i₂
  norm_num [D6₁, TopDigit₁]

theorem row2_zero_position_impossible (ν : Fin 3)
    (i₀ i₁ : Fin D6₂.length) (i₂ : Fin TopDigit₂.length)
    (hpos : ν.val + 5*D6₂[i₀].height + 30*D6₂[i₁].height +
      TopDigit₂[i₂].height = 0) : False := by
  have htop := TopDigit_control_conditions.2.1 i₂
  omega

theorem row3_zero_position_impossible (s : Fin 5)
    (i₀ i₁ : Fin D6₃.length) (i₂ : Fin TopDigit₃.length)
    (hpos : (4 - s.val) + 5*D6₃[i₀].height + 30*D6₃[i₁].height +
      TopDigit₃[i₂].height = 0) : False := by
  have htop := TopDigit_control_conditions.2.2 i₂
  omega

theorem target_position : 4 + 5 * 5 + 30 * 5 + 39 = (219 : ℕ) - 1 := by decide

/-- Uniqueness at degree 218 follows by reading first modulo 5, then
modulo 6 after dividing by 5. The top shift is constant. -/
theorem select_design_positions (μ ν s h₀ h₁ h₂ : ℕ)
    (hμ : μ ≤ 2) (hν : ν ≤ 2) (hs : s ≤ 4)
    (hh₀ : |(h₀ : ℤ) - 5| ≤ 5) (hh₁ : |(h₁ : ℤ) - 5| ≤ 5)
    (htop : h₂ = 39)
    (hpos : μ + ν + (4 - s) + 5*h₀ + 30*h₁ + h₂ = 218) :
    μ + ν = s ∧ h₀ = 5 ∧ h₁ = 5 ∧ h₂ = 39 := by
  rw [abs_le] at hh₀ hh₁
  omega

end Heilbronn.FrobeniusDigits

#print axioms Heilbronn.FrobeniusDigits.D6_coeff
#print axioms Heilbronn.FrobeniusDigits.D6_indexed_coeff
#print axioms Heilbronn.FrobeniusDigits.vandermondeEval_eq
#print axioms Heilbronn.FrobeniusDigits.prod_sum_three_functions
#print axioms Heilbronn.FrobeniusDigits.prod_sum_three_dependent_functions
#print axioms Heilbronn.FrobeniusDigits.sum_mul_grouped_by_label
#print axioms Heilbronn.FrobeniusDigits.D6_option_polynomial_grouped
#print axioms Heilbronn.FrobeniusDigits.D6_fiber_coefficient_eq_indexedCoeff
#print axioms Heilbronn.FrobeniusDigits.D6_option_polynomial_eq_vandermonde
#print axioms Heilbronn.FrobeniusDigits.top_total
#print axioms Heilbronn.FrobeniusDigits.top_monomial
#print axioms Heilbronn.FrobeniusDigits.source_three_digit_option_polynomial_product
#print axioms Heilbronn.FrobeniusDigits.digitwise_vandermonde_factorization
#print axioms Heilbronn.FrobeniusDigits.D6_height_deviation
#print axioms Heilbronn.FrobeniusDigits.D6_option_height_le_four
#print axioms Heilbronn.FrobeniusDigits.D6_zero_height_label
#print axioms Heilbronn.FrobeniusDigits.TopDigit_control_conditions
#print axioms Heilbronn.FrobeniusDigits.select_design_positions
#print axioms Heilbronn.FrobeniusDigits.row1_position_bound
#print axioms Heilbronn.FrobeniusDigits.row2_position_bound
#print axioms Heilbronn.FrobeniusDigits.row3_position_bound
#print axioms Heilbronn.FrobeniusDigits.row1_zero_position_labels
#print axioms Heilbronn.FrobeniusDigits.row1_zero_position_sign
#print axioms Heilbronn.FrobeniusDigits.row2_zero_position_impossible
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
