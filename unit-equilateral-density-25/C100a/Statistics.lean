module

public import C100a.Geometry

@[expose] public section

namespace C100a
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate

def Triple (a b c : ℂ) : Prop := ‖a-b‖ = 1 ∧ ‖b-c‖ = 1 ∧ ‖c-a‖ = 1

theorem Triple.rotate {a b c : ℂ} (h : Triple a b c) (t : ℝ) :
    Triple (unit t*a) (unit t*b) (unit t*c) := by
  simpa only [Triple,← mul_sub,norm_mul,unit_norm,one_mul] using h

theorem Triple.reflect {a b c : ℂ} (h : Triple a b c) :
    Triple (conj a) (conj b) (conj c) := by
  simpa only [Triple,← map_sub,Complex.norm_conj] using h

namespace Pattern
variable (p : Pattern) (L : ℝ)

def avoids : Prop := ∀ (x : Torus) (a b c : ℂ), Triple a b c →
  p.f (x + wrap L a) = 1 → p.f (x + wrap L b) = 1 → p.f (x + wrap L c) = 1 → False

def product (s : List ℂ) (t : ℝ) (x : Torus) :=
  (s.map fun z => p.f (x + wrap L (unit t * z))).prod

def stat (s : List ℂ) := ∫ t, ∫ x, p.product L s t x ∂volume ∂angles

def full (s : List ℂ) := (p.stat L s + p.stat L (s.map conj))/2

theorem stat_motion (s : List ℂ) (b : ℂ) (a : ℝ) :
    p.stat L (s.map fun z => b + unit a*z) = p.stat L s := by
  let u (t : ℝ) := ∫ x, p.product L s t x
  have hp : Function.Periodic u (2*π) := by intro t; simp [u,product]
  refine Eq.trans ?_ (mean_shift u hp a)
  apply integral_congr_ae
  filter_upwards with t
  refine Eq.trans ?_ (integral_add_right_eq_self (p.product L s (t+a)) (wrap L (unit t*b)))
  apply integral_congr_ae
  filter_upwards with x
  simp only [product,List.map_map,Function.comp_def,mul_add,wrap_add,unit_add,mul_assoc,add_assoc]

theorem full_motion (s : List ℂ) (b : ℂ) (a : ℝ) :
    p.full L (s.map fun z => b + unit a*z) = p.full L s := by
  have hc : conj (unit a) = unit (-a) := by
    apply Complex.ext <;> simp [(unit_parts _).1,(unit_parts _).2]
  have he : (s.map fun z => b + unit a*z).map conj =
      (s.map conj).map (fun z => conj b + unit (-a)*z) := by
    simp [Function.comp_def,hc]
  rw [full,he,stat_motion,stat_motion,full]

theorem full_reflect (s : List ℂ) : p.full L (s.map conj) = p.full L s := by
  simp [full,Function.comp_def,add_comm]

theorem full_congruent {α : Type} (w : List α) (u v : α → ℂ)
    (h : ∀ i ∈ w, ∀ j ∈ w, ‖u i - u j‖ = ‖v i - v j‖) :
    p.full L (w.map u) = p.full L (w.map v) := by
  obtain ⟨b,a,h'⟩ := Rigid.isometry (fun i : {i // i ∈ w} => u i.val)
    (fun i => v i.val) (fun i j => h _ i.property _ j.property)
  rcases h' with e|e
  · rw [← p.full_motion L (w.map u) b a,List.map_map]
    exact congrArg _ (List.map_congr_left fun i hi => (e ⟨i,hi⟩).symm)
  · rw [← p.full_reflect L (w.map u),← p.full_motion L _ b a,List.map_map,List.map_map]
    exact congrArg _ (List.map_congr_left fun i hi => (e ⟨i,hi⟩).symm)

theorem full_one (z : ℂ) : p.full L [z] = p.density := by
  have h (v : ℂ) : p.stat L [v] = p.density := by
    simp [stat,product,integral_add_right_eq_self,density]
  rw [full,List.map_singleton,h,h]
  ring

theorem full_two (z w : ℂ) (sc : ℕ) (q : Key) (h : ‖z-w‖ = radius sc q) :
    p.full L [z,w] = p.pairs L sc q := by
  have e : [z,w] = [0,(radius sc q:ℂ)].map (fun x => z + unit (w-z).arg*x) := by
    have hh : unit (w-z).arg * (radius sc q:ℂ) = w-z := by
      rw [← h,norm_sub_rev,mul_comm]
      exact Complex.norm_mul_exp_arg_mul_I _
    simp [hh]
  rw [e,full_motion,full]
  simp [stat,product,pairs,corr]

theorem full_tri (hp : p.avoids L) {a b c : ℂ} (h : Triple a b c) :
    p.full L [a,b,c] = 0 := by
  have he (u v w : ℂ) (hw : Triple u v w) : p.stat L [u,v,w] = 0 := by
    have hz (t : ℝ) (x : Torus) : p.product L [u,v,w] t x = 0 := by
      rcases p.binary (x + wrap L (unit t * u)) with h1|h1
      · simp [product,h1]
      rcases p.binary (x + wrap L (unit t * v)) with h2|h2
      · simp [product,h2]
      rcases p.binary (x + wrap L (unit t * w)) with h3|h3
      · simp [product,h3]
      exact False.elim (hp x _ _ _ (hw.rotate t) h1 h2 h3)
    simp [stat,hz]
  simp [full,he a b c h,he _ _ _ h.reflect]

end Pattern
end
end C100a
