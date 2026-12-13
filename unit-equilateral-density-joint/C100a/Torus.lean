module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import C100a.Spectrum

@[expose] public section

namespace C100a
noncomputable section
open MeasureTheory UnitAddTorus AddCircle
open scoped ComplexConjugate ENNReal

scoped instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
scoped instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
scoped instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Torus := UnitAddTorus (Fin 2)
abbrev Mode := Fin 2 → ℤ

def wrap (L : ℝ) (z : ℂ) : Torus :=
  fun i => ((![z.re/L, z.im/L] i : ℝ) : UnitAddCircle)

@[simp] theorem wrap_zero (L : ℝ) : wrap L 0 = 0 := by
  ext i
  fin_cases i <;> simp [wrap]

theorem wrap_add (L : ℝ) (z w : ℂ) : wrap L (z+w) = wrap L z + wrap L w := by
  funext i
  fin_cases i <;> simp [wrap,add_div]

theorem continuous_wrap (L : ℝ) : Continuous (wrap L) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [wrap] <;> fun_prop

theorem character_add (n : Mode) (x y : Torus) :
    mFourier n (x+y) = mFourier n x * mFourier n y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, zsmul_add,
    toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

structure Pattern where
  f : Torus → ℝ
  meas : Measurable f
  binary : ∀ t, f t = 0 ∨ f t = 1

namespace Pattern
variable (p : Pattern)

def density := ∫ x, p.f x
def corr (y : Torus) := ∫ x, p.f x * p.f (x+y)
def signal (y x : Torus) : ℂ := p.f (x+y)
def mass (n : Mode) := ‖mFourierCoeff (p.signal 0) n‖ ^ 2

theorem signal_mem (y : Torus) : MemLp (p.signal y) 2 volume := by
  refine MemLp.of_bound (Measurable.aestronglyMeasurable ?_) 1 (ae_of_all _ fun x => ?_)
  · exact Complex.continuous_ofReal.measurable.comp
      (p.meas.comp (measurable_id.add measurable_const))
  · rcases p.binary (x+y) with h|h <;> simp [signal,h]

theorem coeff_translate (y : Torus) (n : Mode) :
    mFourierCoeff (p.signal y) n = mFourier n y * mFourierCoeff (p.signal 0) n := by
  simp only [mFourierCoeff, smul_eq_mul, signal, add_zero]
  rw [← integral_const_mul]
  refine Eq.trans ?_ (integral_add_right_eq_self
    (fun x => mFourier n y * (mFourier (-n) x * (p.f x:ℂ))) y)
  apply integral_congr_ae
  filter_upwards with x
  have he : mFourier n y * mFourier (-n) y = 1 := by
    rw [← mFourier_add, add_neg_cancel, mFourier_zero, ContinuousMap.one_apply]
  rw [character_add]
  linear_combination -mFourier (-n) x * (p.f (x+y):ℂ) * he

theorem coeff_lp (y : Torus) (n : Mode) :
    mFourierCoeff ((p.signal_mem y).toLp (p.signal y)) n = mFourierCoeff (p.signal y) n := by
  apply integral_congr_ae
  filter_upwards [(p.signal_mem y).coeFn_toLp] with x hx
  rw [hx]

theorem corr_series (y : Torus) :
    HasSum (fun n => p.mass n * (mFourier n y).re) (p.corr y) := by
  have hs := hasSum_prod_mFourierCoeff ((p.signal_mem 0).toLp (p.signal 0))
    ((p.signal_mem y).toLp (p.signal y))
  have integral_eq : (∫ x, conj (((p.signal_mem 0).toLp (p.signal 0)) x) *
      ((p.signal_mem y).toLp (p.signal y)) x) = (p.corr y : ℂ) := by
    unfold corr
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [(p.signal_mem 0).coeFn_toLp, (p.signal_mem y).coeFn_toLp] with x hx hy
    simp [hx, hy, signal]
  rw [integral_eq] at hs
  refine (RCLike.hasSum_re ℂ hs).congr_fun ?_
  intro n
  change _ = (conj _ * _ : ℂ).re
  rw [coeff_lp, coeff_lp, coeff_translate p y, mul_left_comm, Complex.conj_mul']
  simp [mass,mul_comm,← Complex.ofReal_pow]

theorem energy : HasSum p.mass p.density := by
  have he : p.corr 0 = p.density := by
    apply integral_congr_ae
    filter_upwards with x
    rcases p.binary x with h|h <;> simp [h]
  have hs := p.corr_series 0
  rw [he] at hs
  exact hs.congr_fun fun n => by
    simp only [mFourier,ContinuousMap.coe_mk,Pi.zero_apply,fourier_eval_zero,
      Finset.prod_const_one,Complex.one_re,mul_one]

theorem atom : p.mass 0 = p.density^2 := by
  simp [mass,mFourierCoeff,signal,mFourier_zero,integral_complex_ofReal,density]

end Pattern
end
end C100a
