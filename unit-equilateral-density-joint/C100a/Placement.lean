module

public import C100a.Statistics
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace C100a
noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace Pattern
variable (p : Pattern) (L : ℝ) (P : Probe) (sc : ℕ) (σ : ℂ → ℂ)

def draw (w : ℝ × Torus) : Bits :=
  fun i => if p.f (w.2 + wrap L (unit w.1 * σ (P.z sc i))) = 1 then true else false

theorem draw_meas (i : ℕ) : Measurable (fun w => p.draw L P sc σ w i) := by
  have hc : Continuous (fun w : ℝ × Torus => w.2 + wrap L (unit w.1 * σ (P.z sc i))) :=
    continuous_snd.add ((continuous_wrap L).comp (continuous_unit.fst'.mul continuous_const))
  unfold draw
  exact Measurable.ite (measurableSet_eq_fun (p.meas.comp hc.measurable) measurable_const)
    measurable_const measurable_const

/-- Outside the array the lookup always returns the same default site. Thus even
an arbitrary observation of the infinite bit stream factors through a finite set. -/
theorem draw_int (H : Bits → ℝ) :
    Integrable (fun w => H (p.draw L P sc σ w)) (angles.prod volume) := by
  let n := P.pts.size
  let idx (i : ℕ) : Fin (n+1) := ⟨min i n,by omega⟩
  let obs (b : Fin (n+1) → Bool) := H (fun i => b (idx i))
  let take (w : ℝ × Torus) (i : Fin (n+1)) := p.draw L P sc σ w i.val
  have h (i : ℕ) : P.z sc (idx i) = P.z sc i := by
    have e : P.pt (idx i) = P.pt i := by
      change P.pt (min i n) = _
      rcases le_total i n with h|h
      · rw [min_eq_left h]
      · rw [min_eq_right h]
        simp only [Probe.pt,Array.getElem?_eq_none (le_refl n),Array.getElem?_eq_none h]
    simp only [Probe.z,e]
  have he : (fun w => H (p.draw L P sc σ w)) = obs ∘ take := by
    funext w
    unfold obs Function.comp take
    congr 1
    funext i
    simp only [draw,h]
  rw [he]
  have ht : Measurable take := Measurable.of_eval (fun i => p.draw_meas L P sc σ i.val)
  obtain ⟨c,hc⟩ := Finite.exists_le (fun b => ‖obs b‖)
  exact Integrable.of_bound ((measurable_of_countable obs).comp ht).aestronglyMeasurable c
    (ae_of_all _ fun w => hc (take w))

def E (H : Bits → ℝ) := ∫ w, H (p.draw L P sc σ w) ∂angles.prod volume

theorem E_event (s : List ℕ) :
    p.E L P sc σ (event s) = p.stat L (s.map (σ ∘ P.z sc)) := by
  rw [E,integral_prod _ (p.draw_int L P sc σ _)]
  unfold stat
  apply integral_congr_ae
  filter_upwards with t
  apply integral_congr_ae
  filter_upwards with x
  induction s with
  | nil => simp [product,event,hit]
  | cons i s ih =>
    simp only [product,event,hit] at ih
    rcases p.binary (x + wrap L (unit t * σ (P.z sc i))) with e|e <;>
      simp [event,hit,product,draw,e,Function.comp_def] at ih ⊢
    exact ih

def expect (H : Bits → ℝ) := (p.E L P sc id H + p.E L P sc conj H)/2

theorem expect_event (s : List ℕ) : p.expect L P sc (event s) = p.full L (s.map (P.z sc)) := by
  simp only [expect,E_event,Function.id_comp,full,List.map_map]

def law (hp : p.avoids L) (hs : 0 < sc) : Law sc P p.density (p.pairs L sc) where
  E := p.expect L P sc
  const c := by simp [expect,E]
  plus f g := by
    have h (m : ℂ → ℂ) : p.E L P sc m (fun x => f x + g x) =
        p.E L P sc m f + p.E L P sc m g :=
      integral_add (p.draw_int L P sc m f) (p.draw_int L P sc m g)
    unfold expect
    rw [h,h]
    ring
  mul c f := by
    simp only [expect,E,integral_const_mul]
    ring
  mono f g h := by
    have he (m : ℂ → ℂ) : p.E L P sc m f ≤ p.E L P sc m g :=
      integral_mono (p.draw_int L P sc m f) (p.draw_int L P sc m g) (fun _ => h _)
    exact div_le_div_of_nonneg_right (add_le_add (he _) (he _)) (by norm_num)
  one i := by rw [expect_event,List.map_singleton,full_one]
  two i j := by
    rw [expect_event]
    exact p.full_two L _ _ _ _ (P.distance sc i j)
  tri i j k hij hjk hki := by
    rw [expect_event]
    apply p.full_tri L hp (a:=P.z sc i) (b:=P.z sc j) (c:=P.z sc k)
    simp only [Triple,P.distance,hij,hjk,hki,unit_radius hs,and_self]
  congruent s t hlen h := by
    rw [expect_event, expect_event]
    have he := p.full_congruent L (s.zip t) (fun i => P.z sc i.1) (fun i => P.z sc i.2)
      (fun i hi j hj => by rw [P.distance,P.distance,h i hi j hj])
    simpa only [← Function.comp_def (P.z sc) Prod.fst, ← Function.comp_def (P.z sc) Prod.snd,
      ← List.map_map,List.map_fst_zip hlen.le,List.map_snd_zip hlen.ge] using he

end Pattern
end
end C100a
