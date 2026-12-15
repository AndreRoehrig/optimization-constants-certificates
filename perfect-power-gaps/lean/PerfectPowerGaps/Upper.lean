module

public import PerfectPowerGaps.Definitions

/-!
# The upper bound

Use the Pell identity in A. Dujella, On Hall's conjecture, Acta Arith.
147 (2011), pp. 400–401. The square gives a ceiling on the successor.
No assumption of adjacency or of abc is used.
-/

@[expose] public section

open Filter Real
open scoped Filter

namespace PerfectPowerGaps

theorem pell_large (N : ℕ) :
    ∃ z w : ℕ, N < z ∧ 0 < w ∧ z^2 + 1 = 2 * w^2 := by
  induction N with
  | zero => exact ⟨1, 1, by decide, by decide, by decide⟩
  | succ N ih =>
    obtain ⟨z,w,hz,hw,h⟩ := ih
    refine ⟨3*z+4*w, 2*z+3*w, by omega, by omega, ?_⟩
    nlinarith only [h]

/-- A square just above a cube, with an explicit linear difference. -/
theorem pell_identity (z w : ℕ) (h : z^2 + 1 = 2 * w^2) :
    (4*w*(z^2+9*z+19))^2 = (2*(z^2+6*z+4))^3 + 216*(2*z+11) := by
  calc
    _ = 8 * (2*w^2) * (z^2+9*z+19)^2 := by ring
    _ = _ := by rw [← h]; ring

def pellCube (z : ℕ) : ℕ := (2*(z^2+6*z+4))^3

def pellSquare (z w : ℕ) : ℕ := (4*w*(z^2+9*z+19))^2

theorem pell_estimate {z w : ℕ} (hz : 0 < z) (hw : 0 < w) (heq : z^2 + 1 = 2*w^2) :
    z ≤ pellCube z ∧ pellCube z ∈ powers ∧ pellSquare z w ∈ powers ∧
    pellCube z < pellSquare z w ∧
    Real.log ((pellSquare z w - pellCube z : ℕ) : ℝ) ≤
      Real.log 2808 + (1/6 : ℝ) * Real.log (pellCube z : ℝ) := by
  let x := pellCube z
  let y := pellSquare z w
  have hx : x ∈ powers := ⟨_, 3, show 2 ≤ 2*(z^2+6*z+4) by omega, by decide, rfl⟩
  have hy : y ∈ powers := by
    refine ⟨4*w*(z^2+9*z+19), 2, ?_, by decide, rfl⟩
    nlinarith [Nat.zero_le (w * (z ^ 2 + 9 * z))]
  have hxy : y = x + 216*(2*z+11) := pell_identity z w heq
  have hgap : y-x ≤ 2808*z := by omega
  have hzx : z^6 ≤ x := calc
    _ = (z^2)^3 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (by omega : z^2 ≤ 2*(z^2+6*z+4)) 3
  refine ⟨(Nat.le_self_pow (by decide : (6 : ℕ) ≠ 0) z).trans hzx, hx, hy, by omega, ?_⟩
  have hzR : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have hdR : (0 : ℝ) < ((y-x : ℕ) : ℝ) := by exact_mod_cast (show 0 < y-x by omega)
  have h1 := Real.log_le_log hdR (by exact_mod_cast hgap : ((y-x : ℕ) : ℝ) ≤ 2808*z)
  have h2 := Real.log_le_log (pow_pos hzR 6) (by exact_mod_cast hzx : (z : ℝ)^6 ≤ x)
  rw [Real.log_mul (by norm_num) hzR.ne'] at h1
  rw [Real.log_pow] at h2
  norm_num at h2
  linarith

theorem upper_witness (N : ℕ) :
    ∃ x : ℕ, N ≤ x ∧ x ∈ powers ∧
      Real.log (gap x : ℝ) ≤ Real.log 2808 + (1/6 : ℝ) * Real.log (x : ℝ) := by
  obtain ⟨z, w, hz, hw, heq⟩ := pell_large N
  obtain ⟨hzx,hx,hy,lt,h⟩ := pell_estimate (show 0 < z by omega) hw heq
  have hgap : gap (pellCube z) ≤ pellSquare z w - pellCube z :=
    Nat.sub_le_sub_right (next_le lt hy) _
  refine ⟨_,hz.le.trans hzx,hx, le_trans ?_ h⟩
  apply Real.log_le_log
  · exact_mod_cast gap_pos _
  · exact_mod_cast hgap

theorem upper_frequently {r : ℝ} (hr : 1/6 < r) :
    ∃ᶠ x in alongPowers, score x ≤ r := by
  rw [alongPowers, frequently_inf_principal, frequently_atTop]
  intro L
  obtain ⟨M,hM⟩ := eventually_atTop.1 (big_logs (Real.log 2808 / (r - 1/6)))
  obtain ⟨x,hx,hp,hg⟩ := upper_witness (max L M)
  refine ⟨x, (le_max_left _ _).trans hx, hp, ?_⟩
  have ht := (div_le_iff₀ (sub_pos.mpr hr)).1 (hM x ((le_max_right _ _).trans hx))
  exact (div_le_iff₀ (log_pos_of_power hp)).2 (by linarith)

theorem exponent_le : exponent ≤ 1/6 := by
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := exists_between h
  have hb : alongPowers.IsBoundedUnder (· ≥ ·) score := by
    refine ⟨0, eventually_map.2 ?_⟩
    rw [alongPowers, eventually_inf_principal]
    exact Eventually.of_forall fun _ hx => score_nonneg hx
  exact hr'.not_ge (liminf_le_of_frequently_le (upper_frequently hr) hb)

theorem score_cobounded : alongPowers.IsCoboundedUnder (· ≥ ·) score := by
  refine ⟨1, fun a ha => ?_⟩
  obtain ⟨x,hx,hax⟩ := ((upper_frequently (r:=1) (by norm_num)).and_eventually
    (eventually_map.1 ha)).exists
  exact le_trans hax hx

end PerfectPowerGaps
