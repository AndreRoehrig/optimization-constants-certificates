/- Modified 2026 by André Röhrig for the 219-position construction. See NOTICE. -/
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.CompositeDeterminant
import Submission.EncodingIdentity

namespace Heilbronn.Encoding

/-- The zeroth power-basis coordinate, denoted `φ(ξ)` in Giraudin's
control-column formula. -/
noncomputable def galoisField3Phi (p : ℕ) [Fact p.Prime] (x : GaloisField p 3) : ZMod p :=
  (galoisField3Basis p).repr x 0

/-- The 219-position residue column at degree zero. The third row is
zero and the first two entries still recover the label coordinate. -/
noncomputable def galoisField3ZeroPositionEntry (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) (i : Fin 3) : ZMod p :=
  if i = 0 then Algebra.norm (ZMod p) x ^ 2 else
  if i = 1 then galoisField3Phi p x * Algebra.norm (ZMod p) x ^ 2 else
    0

/-- The first entry is the actual coordinate of the top-label digit power. -/
theorem galoisField3_zero_entry_is_source_coordinate (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) :
    galoisField3ZeroPositionEntry p x 0 =
      (galoisField3Basis p).repr
        (x ^ (2 + 2 * Nat.card (ZMod p) + 2 * Nat.card (ZMod p) ^ 2)) 0 := by
  simpa [galoisField3ZeroPositionEntry, Nat.card_zmod] using
    (galoisField3_top_digit_coordinate_zero p x).symm

/-- Assemble the three source zero-position entries into the actual matrix
shape whose last row is a fixed scalar multiple of the norm row. -/
noncomputable def galoisField3ZeroPositionMatrix (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) : Matrix (Fin 3) (Fin 3) (ZMod p) :=
  fun i j => galoisField3ZeroPositionEntry p (x j) i

theorem galoisField3_zero_position_matrix_eq (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) :
    galoisField3ZeroPositionMatrix p x =
      CompositeWindow.zeroPositionMatrix
        (fun j => Algebra.norm (ZMod p) (x j) ^ 2)
        (fun j => galoisField3Phi p (x j))
        0 := by
  ext i j
  fin_cases i <;>
    simp [galoisField3ZeroPositionMatrix, galoisField3ZeroPositionEntry,
      galoisField3Phi, CompositeWindow.zeroPositionMatrix]

theorem galoisField3_zero_position_det (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) :
    (galoisField3ZeroPositionMatrix p x).det = 0 := by
  rw [galoisField3_zero_position_matrix_eq]
  exact CompositeWindow.zero_position_matrix_det _ _ _

/-- When all three labels share the source's first power-basis coordinate,
all two-by-two minors of the zero-position matrix vanish. -/
theorem galoisField3_zero_position_minor_eq (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3)
    (h01 : galoisField3Phi p (x 0) = galoisField3Phi p (x 1))
    (h02 : galoisField3Phi p (x 0) = galoisField3Phi p (x 2))
    (r s : Fin 3) (hrs : r ≠ s) (a b : Fin 3) (hab : a ≠ b) :
    galoisField3ZeroPositionMatrix p x r a *
      galoisField3ZeroPositionMatrix p x s b =
    galoisField3ZeroPositionMatrix p x r b *
      galoisField3ZeroPositionMatrix p x s a := by
  rw [galoisField3_zero_position_matrix_eq]
  unfold CompositeWindow.zeroPositionMatrix
  fin_cases r <;> fin_cases s <;> fin_cases a <;> fin_cases b <;>
    simp_all <;> ring

/-- Nonzero labels have nonzero squared field norm. -/
theorem galoisField3_nonzero_norm_sq (p : ℕ) [Fact p.Prime]
    {x : GaloisField p 3} (hx : x ≠ 0) :
    Algebra.norm (ZMod p) x ^ 2 ≠ 0 :=
  pow_ne_zero 2 (Algebra.norm_ne_zero_iff.mpr hx)

/-- A rank-one zero-position matrix with nonzero first-row entries forces
all its label coordinates to agree. -/
theorem galoisField3_zero_position_rank_one_phi_eq (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3)
    (hq : ∀ j, Algebra.norm (ZMod p) (x j) ^ 2 ≠ 0)
    (hminor : ∀ a b : Fin 3,
      galoisField3ZeroPositionMatrix p x 0 a *
        galoisField3ZeroPositionMatrix p x 1 b =
      galoisField3ZeroPositionMatrix p x 0 b *
        galoisField3ZeroPositionMatrix p x 1 a) :
    ∀ a b : Fin 3, galoisField3Phi p (x a) = galoisField3Phi p (x b) := by
  intro a b
  rw [galoisField3_zero_position_matrix_eq] at hminor
  have h := hminor a b
  simp only [CompositeWindow.zeroPositionMatrix] at h
  have hcancel :
      Algebra.norm (ZMod p) (x a) ^ 2 *
        Algebra.norm (ZMod p) (x b) ^ 2 * galoisField3Phi p (x b) =
      Algebra.norm (ZMod p) (x a) ^ 2 *
        Algebra.norm (ZMod p) (x b) ^ 2 * galoisField3Phi p (x a) := by
    calc
      _ = Algebra.norm (ZMod p) (x a) ^ 2 *
          (galoisField3Phi p (x b) * Algebra.norm (ZMod p) (x b) ^ 2) := by ring
      _ = Algebra.norm (ZMod p) (x b) ^ 2 *
          (galoisField3Phi p (x a) * Algebra.norm (ZMod p) (x a) ^ 2) := h
      _ = _ := by ring
  exact (mul_left_cancel₀ (mul_ne_zero (hq a) (hq b)) hcancel).symm

theorem galoisField3_zero_position_rank_one_phi_eq_of_nonzero
    (p : ℕ) [Fact p.Prime] (x : Fin 3 → GaloisField p 3)
    (hx : ∀ j, x j ≠ 0)
    (hminor : ∀ a b : Fin 3,
      galoisField3ZeroPositionMatrix p x 0 a *
        galoisField3ZeroPositionMatrix p x 1 b =
      galoisField3ZeroPositionMatrix p x 0 b *
        galoisField3ZeroPositionMatrix p x 1 a) :
    ∀ a b : Fin 3, galoisField3Phi p (x a) = galoisField3Phi p (x b) := by
  apply galoisField3_zero_position_rank_one_phi_eq p x _ hminor
  intro j
  exact galoisField3_nonzero_norm_sq p (hx j)

end Heilbronn.Encoding

#print axioms Heilbronn.Encoding.galoisField3_zero_entry_is_source_coordinate
#print axioms Heilbronn.Encoding.galoisField3_zero_position_matrix_eq
#print axioms Heilbronn.Encoding.galoisField3_zero_position_det
#print axioms Heilbronn.Encoding.galoisField3_zero_position_minor_eq
#print axioms Heilbronn.Encoding.galoisField3_zero_position_rank_one_phi_eq
#print axioms Heilbronn.Encoding.galoisField3_nonzero_norm_sq
#print axioms Heilbronn.Encoding.galoisField3_zero_position_rank_one_phi_eq_of_nonzero
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
