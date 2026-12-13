module

public import C100a.Rotation

@[expose] public section

namespace C100a
noncomputable section
open scoped ComplexConjugate

def Probe.z (P : Probe) (sc i : ℕ) : ℂ :=
  let p := P.pt i
  ⟨Real.sqrt ((P.sx:ℝ)/sc) * (p.a + p.b * Real.sqrt 33),
   Real.sqrt ((P.sy:ℝ)/sc) * (p.c + p.d * Real.sqrt 33)⟩

theorem norm_sq (v : ℂ) : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,sq,sq]

theorem Probe.distance (P : Probe) (sc i j : ℕ) :
    ‖P.z sc i - P.z sc j‖ = radius sc (P.dist i j) := by
  have h (a b k : ℝ) (hk : 0 ≤ k) :
      (Real.sqrt k * a - Real.sqrt k * b)^2 = k*(a-b)^2 := by
    rw [← mul_sub, mul_pow,Real.sq_sqrt hk]
  rw [radius,← Real.sqrt_sq (norm_nonneg (_ - _))]
  congr 1
  rw [norm_sq, Complex.sub_re, Complex.sub_im]
  simp only [z,dist]
  rw [h _ _ _ (by positivity),h _ _ _ (by positivity)]
  push_cast
  have hr : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  simp only [div_eq_mul_inv]
  ring_nf
  simp only [hr]
  ring

theorem unit_radius {sc : ℕ} (h : 0 < sc) : radius sc (sc,0) = 1 := by
  simp [radius,div_self (Nat.cast_pos (α:=ℝ) |>.mpr h).ne']

namespace Rigid

variable {ι : Type} (x y : ι → ℂ)

theorem aligned (h : ∀ i j, ‖x i - x j‖ = ‖y i - y j‖)
    (hz : ∀ i, ‖x i‖ = ‖y i‖) (ho : ∀ i, ‖x i - 1‖ = ‖y i - 1‖) :
    (∀ i, y i = x i) ∨ (∀ i, y i = conj (x i)) := by
  have a (i) := congrArg (fun r : ℝ => r^2) (hz i)
  have b (i) := congrArg (fun r : ℝ => r^2) (ho i)
  have c (i j) := congrArg (fun r : ℝ => r^2) (h i j)
  simp only [norm_sq,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im] at a b c
  have re (i) : (y i).re = (x i).re := by linarith only [a i,b i]
  simp only [re] at a c
  have prod (i j) : (y i).im * (y j).im = (x i).im * (x j).im := by
    linarith only [a i,a j,c i j]
  by_cases h0 : ∀ i, (y i).im = (x i).im
  · exact Or.inl fun i => Complex.ext (re i) (h0 i)
  push Not at h0
  obtain ⟨i,hi⟩ := h0
  have hneg := (sq_eq_sq_iff_eq_or_eq_neg.mp (show (y i).im ^ 2 = (x i).im ^ 2 by
    linarith only [a i])).resolve_left hi
  have hne : (x i).im ≠ 0 := by intro e; rw [e,neg_zero] at hneg; exact hi (hneg.trans e.symm)
  right
  intro j
  refine Complex.ext (re j) ?_
  rw [Complex.conj_im]
  apply mul_left_cancel₀ hne
  have hp := prod i j
  rw [hneg] at hp
  linarith

theorem isometry (h : ∀ i j, ‖x i - x j‖ = ‖y i - y j‖) :
    ∃ b : ℂ, ∃ t : ℝ, (∀ i, y i = b + unit t * x i) ∨
      (∀ i, y i = b + unit t * conj (x i)) := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨0,0,Or.inl (fun i => isEmptyElim i)⟩
  | inr hi =>
    obtain ⟨k⟩ := hi
    by_cases hh : ∀ i, x i = x k
    · refine ⟨y k - x k,0,Or.inl fun i => ?_⟩
      have e := h i k
      rw [hh i,sub_self,norm_zero,eq_comm,norm_eq_zero,sub_eq_zero] at e
      rw [hh i,e,unit_zero,one_mul,sub_add_cancel]
    push Not at hh
    obtain ⟨j,hj⟩ := hh
    let a := x j - x k
    let b := y j - y k
    have ha : a ≠ 0 := sub_ne_zero.mpr hj
    have hn : ‖a‖ = ‖b‖ := h j k
    have hb : b ≠ 0 := norm_ne_zero_iff.mp (hn ▸ norm_ne_zero_iff.mpr ha : ‖b‖ ≠ 0)
    let u (i) := (x i - x k) / a
    let v (i) := (y i - y k) / b
    have d (i l) : ‖u i - u l‖ = ‖v i - v l‖ := by
      unfold u v
      rw [← sub_div, ← sub_div, sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
        norm_div,norm_div,h i l,hn]
    have dz (i) : ‖u i‖ = ‖v i‖ := by unfold u v; rw [norm_div,norm_div,h i k, hn]
    have do' (i) : ‖u i - 1‖ = ‖v i - 1‖ := by
      simpa only [show u j = 1 from div_self ha,show v j = 1 from div_self hb] using d i j
    rcases aligned u v d dz do' with e|e
    · have hu : ‖b/a‖ = 1 := by rw [norm_div,hn,div_self (norm_ne_zero_iff.mpr hb)]
      refine ⟨y k - b/a*x k,(b/a).arg,Or.inl fun i => ?_⟩
      rw [unit_arg hu]
      have eq := (div_eq_iff hb).mp (e i : (y i - y k) / b = (x i - x k) / a)
      linear_combination eq
    · have hu : ‖b/conj a‖ = 1 := by
        rw [norm_div,Complex.norm_conj,hn,div_self (norm_ne_zero_iff.mpr hb)]
      refine ⟨y k - b/conj a * conj (x k),(b/conj a).arg,Or.inr fun i => ?_⟩
      rw [unit_arg hu]
      have eq := (div_eq_iff hb).mp (e i : (y i - y k) / b = conj ((x i - x k) / a))
      rw [map_div₀,map_sub] at eq
      linear_combination eq

end Rigid
end
end C100a
