import C35b.Pivot
/- The weighted checkpoint inequality, with zero candidate weights allowed. -/
noncomputable section
namespace C35b.Selection
open Finset HeavyBallLowerBound Real
variable {g a W : Seq} {c p x y u : ℝ} {l r i j : ℕ}

def mass (c : ℝ) (g : Seq) (l r : ℕ) : ℝ := ∑ j ∈ Ico l r, g j ^ capacityNu c
def cap (c : ℝ) (g : Seq) (l r : ℕ) : ℝ := (mass c g l r) ^ (capacityNu c)⁻¹

theorem nu_pos (hc : 0 < c) : 0 < capacityNu c :=
  div_pos (log_pos (by norm_num)) (log_pos (lt_add_of_pos_right _ (sqrt_pos_of_pos (by linarith))))

theorem mass_pos (c : ℝ) (hg : Positive g) (hl : l < r) : 0 < mass c g l r :=
  sum_pos (fun i _ => rpow_pos_of_pos (hg i) _) ⟨l,mem_Ico.mpr ⟨le_rfl,hl⟩⟩

theorem cap_pos (c : ℝ) (hg : Positive g) (hl : l < r) : 0 < cap c g l r :=
  rpow_pos_of_pos (mass_pos c hg hl) _

theorem mass_split (c : ℝ) (g : Seq) (hl : l < j) (hr : j < r) :
    mass c g l r = mass c g l j + mass c g j r :=
  (sum_Ico_consecutive (fun i => g i ^ capacityNu c) hl.le hr.le).symm

theorem cap_pow (hc : 0 < c) (hg : Positive g) (hl : l < r) :
    (cap c g l r) ^ capacityNu c = mass c g l r :=
  rpow_inv_rpow (mass_pos c hg hl).le (nu_pos hc).ne'

theorem split_le (c : ℝ) (g a : Seq) (hl : l < j) (hr : j < r) :
    a j / c * peak c g a l j * peak c g a j r ≤ peak c g a l r := by
  obtain ⟨S,hs,he⟩ := peak_exists c g a l j
  obtain ⟨T,ht,hf⟩ := peak_exists c g a j r
  rw [he,hf,← pay_split c g a hl hr hs ht]
  exact le_peak _ _ _ (combined hl hr hs ht)

theorem singleton (c : ℝ) (g a : Seq) (hl : l < j) (hr : j < r) :
    pay c g a l r {j} = (a j / c) * (seg g a l j)⁻¹ * (seg g a j r)⁻¹ := by
  simpa using pay_split c g a hl hr (empty_subset _) (empty_subset _)

theorem too_large (hc : 0 < c) (hg : Positive g) (ha : Nonnegative a)
    (hl : l < j) (hr : j < r) (hL : 1 ≤ peak c g a l j * cap c g l j)
    (hR : 1 ≤ peak c g a j r * cap c g j r)
    (hb : peak c g a l r * cap c g l r < 1) : a j < c * cap c g l r := by
  have hlm := mass_pos c hg hl
  have hrm := mass_pos c hg hr
  have hn := (inv_pos.mpr (nu_pos hc)).le
  have hp := peak_pos c hg ha hl
  have hq := peak_pos c hg ha hr
  have hd := cap_pos c hg (hl.trans hr)
  have hxl : cap c g l j ≤ cap c g l r := by
    unfold cap; rw [mass_split c g hl hr]
    exact rpow_le_rpow hlm.le (le_add_of_nonneg_right hrm.le) hn
  have hxr : cap c g j r ≤ cap c g l r := by
    unfold cap; rw [mass_split c g hl hr]
    exact rpow_le_rpow hrm.le (le_add_of_nonneg_left hlm.le) hn
  have he := one_le_mul_of_one_le_of_one_le
    (hL.trans (mul_le_mul_of_nonneg_left hxl hp.le))
    (hR.trans (mul_le_mul_of_nonneg_left hxr hq.le))
  apply (div_lt_iff₀' hc).mp
  calc
    a j / c ≤ a j / c * (peak c g a l j * cap c g l r * (peak c g a j r * cap c g l r)) :=
      le_mul_of_one_le_right (div_nonneg (ha j) hc.le) he
    _ = a j / c * peak c g a l j * peak c g a j r * cap c g l r * cap c g l r := by ring
    _ ≤ peak c g a l r * cap c g l r * cap c g l r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (split_le _ _ _ hl hr) hd.le) hd.le
    _ < cap c g l r := mul_lt_of_lt_one_left hd hb

theorem combine_pow (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) (hp : 0 < p)
    (h1 : p⁻¹ ≤ x+y+u) (h2 : p = u/c*x⁻¹*y⁻¹) :
    (p⁻¹) ^ capacityNu c ≤ x ^ capacityNu c + y ^ capacityNu c := by
  have he : p*(c*x*y)=u := by rw [h2]; field_simp
  have h3 : p⁻¹*u = c*x*y := by rw [← he]; field_simp
  have hg : p⁻¹*p⁻¹ ≤ (x+y)*p⁻¹+c*x*y := by
    linarith [mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hp).le]
  have hsq : (2*p⁻¹ - (x+y))^2 ≤ (x+y)^2+4*c*x*y := by linarith
  have h4 := (le_abs_self _).trans ((sqrt_sq_eq_abs _).symm.le.trans (sqrt_le_sqrt hsq))
  exact (rpow_le_rpow (inv_pos.mpr hp).le (by
    show p⁻¹ ≤ (x+y+√((x+y)^2+4*c*x*y))/2
    linarith) (nu_pos hc).le).trans (capacity_nu_general_c hc hx hy)

theorem pivot_bound (h : Opt c g a W l r) (hl : l < j) (hr : j < r)
    (ht : Tight c g a l r {j})
    (hL : 1 ≤ peak c g a l j * cap c g l j)
    (hR : 1 ≤ peak c g a j r * cap c g j r) :
    1 ≤ peak c g a l r * cap c g l r := by
  have hc := h.hc
  have hp := peak_pos c h.hg h.ha h.hl
  have hj := weight_pos h.ha (ht.2.symm ▸ hp : 0 < pay c g a l r {j}) (mem_singleton_self j)
  have hleft := seg_pos h.hg h.ha hl
  have hright := seg_pos h.hg h.ha hr
  have he := ht.2.symm
  rw [singleton c g a hl hr] at he
  have hb := split_le c g a hl hr
  rw [he] at hb
  have hm : (seg g a l j)⁻¹ ≤ peak c g a l j := by
    simpa using le_peak c g a (empty_subset (Ioo l j))
  have hn : (seg g a j r)⁻¹ ≤ peak c g a j r := by
    simpa using le_peak c g a (empty_subset (Ioo j r))
  have he1 : peak c g a l j ≤ (seg g a l j)⁻¹ := by
    apply le_of_mul_le_mul_left _ (div_pos hj hc)
    apply le_of_mul_le_mul_right _ (inv_pos.mpr hright)
    exact (mul_le_mul_of_nonneg_left hn
      (mul_pos (div_pos hj hc) (peak_pos c h.hg h.ha hl)).le).trans hb
  have he2 : peak c g a j r ≤ (seg g a j r)⁻¹ := by
    refine le_of_mul_le_mul_left ?_ (mul_pos (div_pos hj hc) (inv_pos.mpr hleft))
    rw [le_antisymm he1 hm] at hb
    exact hb
  rw [le_antisymm he1 hm, inv_mul_eq_div,one_le_div hleft] at hL
  rw [le_antisymm he2 hn, inv_mul_eq_div,one_le_div hright] at hR
  have hsum : (seg g a l r)⁻¹ ≤ peak c g a l r := by
    simpa using le_peak c g a (empty_subset (Ioo l r))
  have h1 := (inv_le_inv₀ hp (inv_pos.mpr (seg_pos h.hg h.ha h.hl))).mpr hsum
  rw [inv_inv, seg_split _ _ hl hr, add_right_comm] at h1
  have hh := combine_pow hc hleft hright hp h1 he
  rw [mul_comm, ← inv_le_iff_one_le_mul₀ hp]
  apply (rpow_le_rpow_iff (inv_pos.mpr hp).le (cap_pos c h.hg h.hl).le (nu_pos hc)).mp
  rw [cap_pow hc h.hg h.hl, mass_split c g hl hr, ← cap_pow hc h.hg hl, ← cap_pow hc h.hg hr]
  exact hh.trans (add_le_add (rpow_le_rpow hleft.le hL (nu_pos hc).le)
    (rpow_le_rpow hright.le hR (nu_pos hc).le))


/-- The minimum selection cost is at most the capacity of the primitive gaps. -/
theorem capacity (hc : 0 < c) (hg : Positive g) (ha : Nonnegative a) (hl : l < r) :
    1 ≤ peak c g a l r * cap c g l r := by
  induction hlen : r-l using Nat.strong_induction_on generalizing a l r with
  | ind n ih =>
    have hd := cap_pos c hg hl
    by_cases he : (Ioo l r).Nonempty
    · let W : Seq := fun j => a j + c * cap c g l r + 1
      have hw (j) : a j < W j := by unfold W; linarith [mul_pos hc hd]
      obtain ⟨b,hb,hmin⟩ := minimizer c hg hl (show Nonnegative W from
        fun i => (ha i).trans (hw i).le)
      have hn : Nonnegative b := hb.1
      have hle : peak c g b l r ≤ peak c g a l r :=
        hmin (show a ∈ Set.Icc (0:Seq) W from ⟨ha,fun i => (hw i).le⟩)
      apply le_trans _ (mul_le_mul_of_nonneg_right hle hd.le)
      by_contra! hbad
      have hL (i) (hi : i ∈ Ioo l r) : 1 ≤ peak c g b l i * cap c g l i := by
        obtain ⟨hl', hr'⟩ := mem_Ioo.mp hi
        exact ih (i-l) (by omega) hn hl' rfl
      have hR (i) (hi : i ∈ Ioo l r) : 1 ≤ peak c g b i r * cap c g i r := by
        obtain ⟨hl', hr'⟩ := mem_Ioo.mp hi
        exact ih (r-i) (by omega) hn hr' rfl
      have hfree (i) (hi : i ∈ Ioo l r) : b i < W i := by
        have hlt := too_large hc hg hn (mem_Ioo.mp hi).1 (mem_Ioo.mp hi).2 (hL i hi) (hR i hi) hbad
        unfold W
        linarith [ha i]
      have ho : Opt c g b W l r := ⟨hc,hg,hl,hn,hb.2,hfree,hmin⟩
      obtain ⟨j,hj,ht⟩ := ho.pivot he
      exact (not_le.mpr hbad) (pivot_bound ho (mem_Ioo.mp hj).1 (mem_Ioo.mp hj).2 ht
        (hL j hj) (hR j hj))
    · have hr : r = l+1 := by
        by_contra hlt
        exact he ⟨l+1,mem_Ioo.mpr (by omega)⟩
      subst r
      have hm : cap c g l (l+1) = g l := by
        simp [cap,mass,Real.rpow_rpow_inv (hg l).le (nu_pos hc).ne']
      have hs : seg g a l (l+1) = g l := by simp [seg,not_nonempty_iff_eq_empty.mp he]
      rw [hm, ← div_le_iff₀ (hg l)]
      simpa [hs,one_div] using le_peak c g a (empty_subset (Ioo l (l+1)))

end C35b.Selection
