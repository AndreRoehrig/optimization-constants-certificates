module

public import C100a.Separation

@[expose] public section

namespace C100a
noncomputable section
open MeasureTheory Set Filter Topology

def closedSquare (v : Plane) (R : ℝ) := Icc v (fun i => v i + R)

/-- Supremum over all translates of the closed square of side R. -/
def windowDensity (S : Set Plane) (R : ℝ) :=
  ⨆ v : Plane, volume.real (S ∩ closedSquare v R) / R^2

def upperBanachDensity (S : Set Plane) : ℝ := limsup (windowDensity S) atTop

def triangleDensity : ℝ := sSup {d | ∃ S : Set Plane,
  NullMeasurableSet S volume ∧ Avoids S ∧ d = upperBanachDensity S}

theorem boundary_null (v : Plane) (R : ℝ) : square v R =ᵐ[volume] closedSquare v R := by
  have e : square v R = univ.pi (fun i => Ioc (v i) (v i + R)) := by
    ext x; simp [square,Set.mem_pi]
  rw [e,volume_pi]
  exact Measure.univ_pi_Ioc_ae_eq_Icc (f:=v) (g:=fun i => v i + R)

theorem volume_square (v : Plane) {R : ℝ} (hR : 0 ≤ R) :
    volume (closedSquare v R) = ENNReal.ofReal (R^2) := by
  rw [closedSquare,Real.volume_Icc_pi]
  simp [ENNReal.ofReal_pow hR]

theorem area_fraction_le (S : Set Plane) (v : Plane) {R : ℝ} (hR : 0 < R) :
    volume.real (S ∩ closedSquare v R) / R^2 ≤ 1 := by
  apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
  have he := volume_square v hR.le
  have hfin : volume (closedSquare v R) ≠ ⊤ := by rw [he]; exact ENNReal.ofReal_ne_top
  apply (measureReal_mono inter_subset_right hfin).trans
  rw [measureReal_def,he,ENNReal.toReal_ofReal (sq_nonneg _),one_mul]

theorem window_nonneg (S : Set Plane) (R : ℝ) : 0 ≤ windowDensity S R :=
  Real.iSup_nonneg (fun _ => div_nonneg measureReal_nonneg (sq_nonneg _))

theorem window_bound {cert : Cert} {witness : Joint.Pair} (ok : Joint.check witness cert = true)
    (radial : Radial.verify cert = true)
    {S : Set Plane} (hS : NullMeasurableSet S volume) (h : Avoids S)
    {R : ℝ} (hR : 0 < R) : windowDensity S R ≤ cutoff*(1+2/R)^2 := by
  apply ciSup_le
  intro v
  rw [← measureReal_congr (ae_eq_set_inter (show S =ᵐ[volume] S from .rfl) (boundary_null v R))]
  have hi := (div_le_iff₀ (show 0 < (R+2)^2 by positivity)).mp (square_bound ok radial hS h v hR)
  refine le_trans (div_le_div_of_nonneg_right hi (sq_nonneg R)) (le_of_eq ?_)
  field_simp

theorem upper_bound {cert : Cert} {witness : Joint.Pair} (ok : Joint.check witness cert = true)
    (radial : Radial.verify cert = true)
    {S : Set Plane} (hS : NullMeasurableSet S volume) (h : Avoids S) :
    upperBanachDensity S ≤ cutoff := by
  have ht : Tendsto (fun R : ℝ => 2/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hq : Tendsto (fun R : ℝ => cutoff*(1+2/R)^2) atTop (𝓝 cutoff) := by
    simpa using (tendsto_const_nhds (x:=cutoff)).mul
      (((tendsto_const_nhds (x:=(1:ℝ))).add ht).pow 2)
  have he : ∀ᶠ R in atTop, windowDensity S R ≤ cutoff*(1+2/R)^2 :=
    (eventually_gt_atTop 0).mono (fun _ hR => window_bound ok radial hS h hR)
  exact (limsup_le_limsup he (isCoboundedUnder_le_of_le _ (window_nonneg S))
    hq.isBoundedUnder_le).trans_eq hq.limsup_eq

/-- Upper bound for the supremum over all Lebesgue-measurable avoiding sets. -/
theorem triangle_density_le_of_check {cert : Cert} {witness : Joint.Pair} (ok : Joint.check witness cert = true)
    (radial : Radial.verify cert = true) : triangleDensity ≤ cutoff := by
  refine Real.sSup_le ?_ (le_trans (by norm_num) cutoff_bracket.1.le)
  rintro _ ⟨S,hS,h,rfl⟩
  exact upper_bound ok radial hS h

end
end C100a
