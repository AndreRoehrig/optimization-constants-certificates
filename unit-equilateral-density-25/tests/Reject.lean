module

import C100aNative.Radial

/-! Small rejection tests for the checkers. These use ordinary reduction. -/
open C100a C100a.Jet C100a.Radial

private def line : Probe :=
  {depth := 3, sx := 1, sy := 1, bound := 0, pts := #[⟨0,0,0,0⟩, ⟨1,0,0,0⟩, ⟨2,0,0,0⟩]}

-- A genuine translation, a distance mismatch and a false unit triangle.
example : (Row.move 1 [0,1] [1,2]).good line 1 = true := by decide
example : (Row.move 1 [0,1] [0,2]).good line 1 = false := by decide
example : (Row.tri (-1) 0 1 2).good line 1 = false := by decide

-- A bound attained only with both bits true. Both restrictions must be checked.
example : (Poly.mono 7 [0,1]).check 7 2 = true := by decide
example : (Poly.mono 7 [0,1]).check 6 2 = false := by decide
example : (Poly.mono 7 [0,1]).check 7 1 = false := by decide

-- Unequal sums, missing mass and impossible radii.
example : sameSums [((0,0),1),((0,0),2)] [((0,0),3)] = true := by decide
example : sameSums [((0,0),1)] [((1,0),1)] = false := by decide
example : (default : Cert).ok = false := by decide
example : goodRadius 1 (-1,0) = false := by decide
example : goodRadius 1 (1,0) = true := by decide +kernel

-- A wrong constant polynomial solves neither the normalized problem nor the
-- residual check. A zero endpoint margin cannot cover a nondegenerate cell.
example : validPiece 0 [factor] = false := by decide
example : connected #[[0]] 0 = false := by decide
example : connected #[[factor,0],[factor,1]] 1 = false := by decide
example : safe 1 0 = false := by decide
