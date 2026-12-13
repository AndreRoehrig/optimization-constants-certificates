module

public import C100a.Square

@[expose] public section

namespace C100a
noncomputable section
open MeasureTheory Set
namespace Tile

/-- If both residues lie in the cropped region, the actual displacement
of absolute value at most one is uniquely determined by its residue. -/
theorem lift_one {R x y d : ℝ} (hR : 0 < R)
    (hx : 0 < (R+2)*x ∧ (R+2)*x ≤ R) (hy : 0 < (R+2)*y ∧ (R+2)*y ≤ R)
    (hd : |d| ≤ 1) (e : (x:UnitAddCircle) - (y:UnitAddCircle) = ↑(d/(R+2))) :
    (R+2)*x - (R+2)*y = d := by
  have hp : 0 < R+2 := by linarith
  have h (w : ℝ) (hw : -1 < (R+2)*w ∧ (R+2)*w ≤ R+1) :
      w ∈ Ioc (-1/(R+2)) (-1/(R+2)+1) := by
    constructor
    · apply (div_lt_iff₀ hp).mpr; linarith
    · apply le_of_mul_le_mul_left _ hp
      rw [mul_add,mul_div_cancel₀ _ hp.ne']
      linarith
  have h1 := h x (by constructor <;> linarith)
  have h2 := h (d/(R+2)+y) (by
    rw [mul_add,mul_div_cancel₀ _ hp.ne']
    obtain ⟨_,_⟩ := abs_le.mp hd
    constructor <;> linarith)
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ioc h1 h2).mp
    (by rw [AddCircle.coe_add]; exact sub_eq_iff_eq_add.mp e)
  rw [he,mul_add,mul_div_cancel₀ _ hp.ne',add_sub_cancel_right]

variable {S : Set Plane} {R : ℝ} {v : Plane}

def lift (v : Plane) (R : ℝ) (x : Torus) := embed v R (representative x)

theorem lift_edge (hR : 0 < R) {t : Torus} {a b : ℂ}
    (ha : representative (t + wrap (R+2) a) ∈ crop S v R)
    (hb : representative (t + wrap (R+2) b) ∈ crop S v R)
    (hd : ‖a-b‖ = 1) :
    ‖point (lift v R (t + wrap (R+2) a)) - point (lift v R (t + wrap (R+2) b))‖ = 1 := by
  let x := t + wrap (R+2) a
  let y := t + wrap (R+2) b
  have he (i : Fin 2) : (representative x i : UnitAddCircle) - (representative y i : UnitAddCircle)
      = wrap (R+2) (a-b) i := by
    have h : wrap (R+2) a = wrap (R+2) (a-b) + wrap (R+2) b := by
      rw [← wrap_add,sub_add_cancel]
    rw [rep_coe,rep_coe]
    change (t + wrap (R+2) a) i - (t + wrap (R+2) b) i = _
    rw [h, Pi.add_apply,Pi.add_apply,Pi.add_apply]
    abel
  have eq : point (lift v R x) - point (lift v R y) = a-b := by
    apply Complex.ext
    · change (R+2)*representative x 0 + v 0 - ((R+2)*representative y 0 + v 0) = (a-b).re
      rw [add_sub_add_right_eq_sub]
      exact lift_one hR (in_crop ha 0) (in_crop hb 0) ((Complex.abs_re_le_norm _).trans hd.le)
        (he 0)
    · change (R+2)*representative x 1 + v 1 - ((R+2)*representative y 1 + v 1) = (a-b).im
      rw [add_sub_add_right_eq_sub]
      exact lift_one hR (in_crop ha 1) (in_crop hb 1) ((Complex.abs_im_le_norm _).trans hd.le)
        (he 1)
  exact (congrArg (‖·‖) eq).trans hd

theorem repeat_avoids (hS : MeasurableSet S) (h : Avoids S) (v : Plane) (hR : 0 < R) :
    (repeatSet (measurable_crop hS v R)).avoids (R+2) := by
  intro t a b c htri ha hb hc
  rw [occupied] at ha hb hc
  exact h _ ha.1 _ hb.1 _ hc.1
    ⟨lift_edge hR ha hb htri.1,lift_edge hR hb hc htri.2.1,lift_edge hR hc ha htri.2.2⟩

theorem borel_bound {cert : Cert} {witness : Joint.Pair} (ok : Joint.check witness cert = true)
    (radial : Radial.verify cert = true)
    (hS : MeasurableSet S) (h : Avoids S) (v : Plane) (hR : 0 < R) :
    volume.real (S ∩ square v R) / (R+2)^2 ≤ cutoff := by
  have he := periodic_bound_of_check ok radial (by linarith : 0 < R+2) (repeat_avoids hS h v hR)
  rwa [repeat_density _ (crop_subset hR S v),crop_area hR] at he

end Tile

/-- Uniform finite-square bound, including sets measurable in the completion. -/
theorem square_bound {cert : Cert} {witness : Joint.Pair} (ok : Joint.check witness cert = true)
    (radial : Radial.verify cert = true)
    {S : Set Plane} (hS : NullMeasurableSet S volume) (h : Avoids S)
    (v : Plane) {R : ℝ} (hR : 0 < R) :
    volume.real (S ∩ square v R) / (R+2)^2 ≤ cutoff := by
  let T := (toMeasurable volume Sᶜ)ᶜ
  have ht : T ⊆ S := compl_subset_comm.mp (subset_toMeasurable volume Sᶜ)
  have hm : MeasurableSet T := (measurableSet_toMeasurable _ _).compl
  have ha : Avoids T := fun a ea b eb c ec => h a (ht ea) b (ht eb) c (ht ec)
  have he : (T ∩ square v R : Set Plane) =ᵐ[volume] S ∩ square v R := by
    filter_upwards [hS.compl.toMeasurable_ae_eq] with x hx
    change (x ∈ toMeasurable volume Sᶜ) ↔ (x ∈ Sᶜ) at hx
    simp only [T,mem_inter_iff,mem_compl_iff,hx,not_not]
  rw [← measureReal_congr he]
  exact Tile.borel_bound ok radial hm ha v hR

end
end C100a
