module

public import C100a.Periodic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

namespace C100a
noncomputable section
open MeasureTheory UnitAddTorus Set

/-- Planar Lebesgue measure is the product of the two real volumes.
We use the complex norm for all distances. -/
abbrev Plane := Fin 2 → ℝ
def point (x : Plane) : ℂ := ⟨x 0,x 1⟩

def Avoids (S : Set Plane) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, Triple (point a) (point b) (point c) → False

def square (v : Plane) (R : ℝ) : Set Plane := {x | ∀ i, x i ∈ Ioc (v i) (v i + R)}

theorem measurable_square (v : Plane) (R : ℝ) : MeasurableSet (square v R) :=
  MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)

namespace Tile

def representative (x : Torus) : Plane := (measurableEquivPiIoc 0 x).val

theorem measurable_rep : Measurable representative :=
  measurable_subtype_coe.comp (measurableEquivPiIoc 0).measurable

theorem rep_coe (x : Torus) (i : Fin 2) : (representative x i : UnitAddCircle) = x i :=
  congrFun ((measurableEquivPiIoc 0).symm_apply_apply x) i

theorem coe_rep {y : Plane} (h : y ∈ square 0 1) :
    representative (fun i => (y i : UnitAddCircle)) = y :=
  congrArg Subtype.val ((measurableEquivPiIoc 0).apply_symm_apply ⟨y,h⟩)

variable {S : Set Plane} {R : ℝ} {v : Plane}

def repeatSet (hS : MeasurableSet S) : Pattern where
  f := (representative ⁻¹' S).indicator 1
  meas := measurable_one.indicator (hS.preimage measurable_rep)
  binary x := by
    by_cases hx : representative x ∈ S <;> simp [Set.indicator,hx]

theorem occupied (hS : MeasurableSet S) (x : Torus) :
    (repeatSet hS).f x = 1 ↔ representative x ∈ S := by
  by_cases hx : representative x ∈ S <;> simp [repeatSet,Set.indicator,hx]

theorem repeat_density (hS : MeasurableSet S) (hs : S ⊆ square 0 1) :
    (repeatSet hS).density = volume.real S := by
  rw [Pattern.density,integral_preimage _ (0:Plane)]
  change (∫ y in square 0 1, (repeatSet hS).f (fun i => (y i:UnitAddCircle))) = _
  have hi : ∀ y ∈ square 0 1, (repeatSet hS).f (fun i => (y i:UnitAddCircle)) =
      (S.indicator 1 y : ℝ) := by
    intro y hy
    let x : Torus := fun i => (y i:UnitAddCircle)
    have e : x ∈ representative ⁻¹' S ↔ y ∈ S := by
      change representative x ∈ S ↔ _
      rw [show representative x = y from coe_rep hy]
    change ((representative ⁻¹' S).indicator 1 x : ℝ) = S.indicator 1 y
    by_cases hm : y ∈ S
    · rw [indicator_of_mem (e.mpr hm),indicator_of_mem hm]; rfl
    · rw [indicator_of_notMem (mt e.mp hm),indicator_of_notMem hm]
  rw [setIntegral_congr_fun (measurable_square 0 1) hi,integral_indicator_one hS,
    measureReal_def,Measure.restrict_apply hS, inter_eq_self_of_subset_left hs]
  rfl

def embed (v : Plane) (R : ℝ) (x : Plane) : Plane := (R+2) • x + v

def crop (S : Set Plane) (v : Plane) (R : ℝ) := (embed v R) ⁻¹' (S ∩ square v R)

theorem measurable_crop (hS : MeasurableSet S) (v : Plane) (R : ℝ) :
    MeasurableSet (crop S v R) :=
  (hS.inter (measurable_square v R)).preimage (by unfold embed; fun_prop)

theorem in_crop {x : Plane} (hx : x ∈ crop S v R) (i : Fin 2) :
    0 < (R+2) * x i ∧ (R+2) * x i ≤ R := by
  have hi := hx.2 i
  change v i < (R+2)*x i + v i ∧ (R+2)*x i + v i ≤ v i + R at hi
  constructor <;> linarith

theorem crop_subset (hR : 0 < R) (S : Set Plane) (v : Plane) : crop S v R ⊆ square 0 1 := by
  intro x hx i
  obtain ⟨ha,hb⟩ := in_crop hx i
  change 0 < x i ∧ x i ≤ 0+1
  constructor
  · exact pos_of_mul_pos_right ha (by linarith)
  · apply le_of_mul_le_mul_left _ (show 0 < R+2 by linarith)
    linarith

theorem crop_area (hR : 0 < R) (S : Set Plane) (v : Plane) :
    volume.real (crop S v R) = volume.real (S ∩ square v R) / (R+2)^2 := by
  change volume.real ((fun x : Plane => (R+2) • x) ⁻¹'
    ((fun x => x+v) ⁻¹' (S ∩ square v R))) = _
  rw [measureReal_def, Measure.addHaar_preimage_smul volume (show R+2 ≠ 0 by linarith),
    measure_preimage_add_right, Module.finrank_pi,Fintype.card_fin,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (by positivity),
    measureReal_def,div_eq_mul_inv,mul_comm]

end Tile
end
end C100a
