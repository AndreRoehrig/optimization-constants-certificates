/- Copyright (c) 2026 André Röhrig. Released under Apache-2.0. -/
import Submission.HeilbronnStatement

/-! Pass from the fixed rational statement to the supremum over real savings.
All area and square predicates are exactly the ones in the board's definition. -/
namespace Heilbronn
open OAI.Problem355 BigOSpeedrun.HeilbronnTriangle Filter

/-- A fixed power saving with a size-independent positive constant. -/
def Admissible (η : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ P : Finset Point, P.card = n ∧ pointsInUnitSquare P ∧
      triangleAreasAtLeast P (c * Real.rpow (n : ℝ) (-2 + η))

noncomputable def savingExponent : ℝ := sSup {η | Admissible η}

private theorem square_area_le {p q r : Point} (hp : pointInUnitSquare p)
    (hq : pointInUnitSquare q) (hr : pointInUnitSquare r) : triangleArea p q r ≤ 1 := by
  rcases hp with ⟨hp₁, hp₂, hp₃, hp₄⟩
  rcases hq with ⟨hq₁, hq₂, hq₃, hq₄⟩
  rcases hr with ⟨hr₁, hr₂, hr₃, hr₄⟩
  have prod (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg x) hy).trans hx
  have h₁ := prod (q.1 - p.1) (r.2 - p.2) (by rw [abs_le]; constructor <;> linarith)
    (by rw [abs_le]; constructor <;> linarith)
  have h₂ := prod (q.2 - p.2) (r.1 - p.1) (by rw [abs_le]; constructor <;> linarith)
    (by rw [abs_le]; constructor <;> linarith)
  unfold triangleArea
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact le_trans (abs_sub _ _) (by linarith)

theorem savings_bounded : BddAbove {η : ℝ | Admissible η} := by
  refine ⟨2, ?_⟩
  rintro η ⟨c, hc, N, h⟩
  by_contra! hη
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-2 + η)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < -2 + η)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hlarge⟩ :=
    ((eventually_ge_atTop (max N 3)).and (hlim.eventually (eventually_gt_atTop (1 / c)))).exists
  obtain ⟨P, hcard, hsq, ha⟩ := h n (le_trans (le_max_left _ _) hn)
  have hthree : 2 < P.card := by omega
  obtain ⟨p,q,r,hp,hq,hr,hpq,hpr,hqr⟩ := Finset.two_lt_card_iff.mp hthree
  have hl : 1 < c * (n : ℝ) ^ (-2 + η) := (div_lt_iff₀' hc).mp hlarge
  exact (not_lt.mpr ((ha p hp q hq r hr hpq hpr hqr).trans
    (square_area_le (hsq p hp) (hsq q hq) (hsq r hr)))) hl

/-- Rational density makes the limiting number a lower bound for the
supremum, without claiming an estimate at the limiting power itself. -/
theorem savingExponent_ge_of_family
    (family : ∀ t : ℚ, 0 ≤ t → t < 2 / 13096 → Bound t) :
    (1 : ℝ) / 6548 ≤ savingExponent := by
  by_contra! h
  obtain ⟨t, tl, tu⟩ := exists_rat_btwn
    (show max savingExponent 0 < (1 : ℝ) / 6548 from max_lt h (by norm_num))
  have ht : 0 ≤ t := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) tl).le
  have hu : t < 2 / 13096 := by
    have htu : (t : ℝ) < 2 / 13096 := by linarith
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    exact htu
  have hmem : (t : ℝ) ∈ {η : ℝ | Admissible η} := family t ht hu
  exact (not_lt.mpr (show (t : ℝ) ≤ savingExponent from le_csSup savings_bounded hmem))
    (lt_of_le_of_lt (le_max_left _ _) tl)

end Heilbronn
