module

public import PerfectPowerGaps.Definitions

/-!
# The rational abc inequality for a nonprimitive difference

The factor g in the radical estimate is essential when the two powers have
a common factor. Here we cancel it before taking logarithms.
-/

@[expose] public section

namespace PerfectPowerGaps

def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p

def AbcAt (η K : ℝ) : Prop :=
  ∀ u v w : ℕ, 0 < u → 0 < v → u.Coprime v → u + v = w →
    (w : ℝ) ≤ K * (rad (u*v*w) : ℝ) ^ (1+η)

def AbcInput : Prop :=
  ∀ n : ℕ, ∃ K : ℝ, 1 ≤ K ∧ AbcAt (1 / ((n : ℝ) + 1)) K

theorem rad_pos {t : ℕ} (ht : 0 < t) : 0 < rad t :=
  Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd t) ht

theorem rad_reduced {a b i j u v w : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hv : 0 < v) (hu : u ∣ a^i) (hw : w ∣ b^j) :
    rad (u*v*w) ≤ a*v*b := by
  have sub : (u*v*w).primeFactors ⊆ (a*v*b).primeFactors := by
    intro p hp
    obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
    refine Nat.mem_primeFactors.mpr ⟨hpr, ?_, by positivity⟩
    rcases hpr.dvd_mul.mp hdiv with h | h
    · rcases hpr.dvd_mul.mp h with h' | h'
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (hpr.dvd_of_dvd_pow (dvd_trans h' hu)) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h' _) _
    · exact dvd_mul_of_dvd_right (hpr.dvd_of_dvd_pow (dvd_trans h hw)) _
  apply Nat.le_of_dvd (by positivity)
  exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) sub)
    (Nat.prod_primeFactors_dvd _)

theorem reduced_abc {η K : ℝ} (hη : 0 ≤ η) (hK : 1 ≤ K) (habc : AbcAt η K)
    {x y a b i j : ℕ} (ha : 0 < a) (hb : 0 < b) (hx : x = a^i) (hy : y = b^j)
    (lt : x < y) :
    Real.log (y : ℝ) ≤ Real.log K + (1+η) *
      (Real.log (a : ℝ) + Real.log ((y-x : ℕ) : ℝ) + Real.log (b : ℝ)) := by
  let g := x.gcd y
  let u := x/g
  let w := y/g
  let v := w-u
  have x0 : 0 < x := hx.symm ▸ pow_pos ha i
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ x0
  have hgu : g*u = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have hgw : g*w = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  have huw : u < w := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le g)
    rwa [hgu,hgw]
  have hu : 0 < u := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hgu; omega)
  have hv : 0 < v := Nat.sub_pos_of_lt huw
  have hw : 0 < w := hu.trans huw
  have hc : u.Coprime v := (Nat.coprime_sub_self_right huw.le).mpr
    (Nat.coprime_div_gcd_div_gcd hg)
  have hgv : g*v = y-x := by rw [show v = w-u from rfl, Nat.mul_sub, hgw, hgu]
  have hd : 0 < y-x := Nat.sub_pos_of_lt lt
  have h1 := habc u v w hu hv hc (Nat.add_sub_of_le huw.le)
  have hru : u ∣ a^i := ⟨g, by rw [mul_comm, hgu, hx]⟩
  have hrw : w ∣ b^j := ⟨g, by rw [mul_comm, hgw, hy]⟩
  let R := rad (u*v*w)
  have hR : 0 < R := rad_pos (by positivity : 0 < u*v*w)
  have hgr : g*R ≤ a*(y-x)*b := calc
    _ ≤ g*(a*v*b) := Nat.mul_le_mul_left g (rad_reduced ha hb hv hru hrw)
    _ = _ := by rw [← hgv]; ring
  have h0 : 0 < K := by linarith
  have g1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have g0 : (0 : ℝ) < g := by linarith
  have r0 : (0 : ℝ) < R := by exact_mod_cast hR
  have w0 : (0 : ℝ) < w := by exact_mod_cast hw
  have a0 : (0 : ℝ) < a := by exact_mod_cast ha
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have d0 : (0 : ℝ) < ((y-x : ℕ) : ℝ) := by exact_mod_cast hd
  change (w : ℝ) ≤ K * (R : ℝ)^(1+η) at h1
  have h2 := Real.log_le_log w0 h1
  rw [Real.log_mul h0.ne' (by positivity), Real.log_rpow r0] at h2
  have h3 := Real.log_le_log (mul_pos g0 r0)
    (show (g : ℝ)*R ≤ (a : ℝ)*((y-x : ℕ) : ℝ)*b by exact_mod_cast hgr)
  rw [Real.log_mul g0.ne' r0.ne', Real.log_mul (by positivity) b0.ne',
    Real.log_mul a0.ne' d0.ne'] at h3
  have h4 : Real.log (y : ℝ) = Real.log (g : ℝ) + Real.log (w : ℝ) := by
    rw [← Real.log_mul g0.ne' w0.ne', ← Nat.cast_mul, hgw]
  linarith only [h2,h4,mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1+η by linarith),
    mul_nonneg hη (Real.log_nonneg g1)]

end PerfectPowerGaps
