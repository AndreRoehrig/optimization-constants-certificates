module

public import C100aNative.Radial
public import C100a.Decay
public import C100a.Spectrum

@[expose] public section

namespace C100a.Radial
noncomputable section

theorem rs_pos : (0 : ℝ) < rs := by norm_num [rs]
theorem steps_pos : (0 : ℝ) < steps := by norm_num [steps]
theorem root_pos : (0 : ℝ) < rootScale := by norm_num [rootScale]

theorem root_bounds :
    (rootFloor : ℝ) ≤ Real.sqrt 33 * rootScale ∧
    Real.sqrt 33 * rootScale ≤ (rootFloor : ℝ)+1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33)
  have a : (0:ℝ) ≤ rootFloor := by norm_num [rootFloor]
  have b : 0 ≤ Real.sqrt 33 * rootScale := mul_nonneg (Real.sqrt_nonneg _) root_pos.le
  rw [← sq_le_sq₀ a b, ← sq_le_sq₀ b (show 0 ≤ (rootFloor:ℝ)+1 by positivity),mul_pow,h]
  norm_num [rootFloor,rootScale]

def sqKey (q : Key) := (q.1:ℝ) + (q.2:ℝ) * Real.sqrt 33

theorem key_bounds (q : Key) :
    (lower q : ℝ) ≤ sqKey q * rootScale ∧ sqKey q * rootScale ≤ (upper q:ℝ) := by
  unfold lower upper sqKey
  rw [add_mul,mul_assoc]
  obtain ⟨hl,hr⟩ := root_bounds
  by_cases h : q.2 < 0
  · have hn : (q.2:ℝ) ≤ 0 := by exact_mod_cast h.le
    simp only [h,↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_one]
    exact ⟨add_le_add_right (mul_le_mul_of_nonpos_left hr hn) _,
      add_le_add_right (mul_le_mul_of_nonpos_left hl hn) _⟩
  · have hn : (0:ℝ) ≤ q.2 := by exact_mod_cast le_of_not_gt h
    simp only [h,↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_one]
    exact ⟨add_le_add_right (mul_le_mul_of_nonneg_left hl hn) _,
      add_le_add_right (mul_le_mul_of_nonneg_left hr hn) _⟩

variable {sc : Nat} {q : Key}

theorem radius_bounds (hsc : 0 < sc) (hq : goodRadius sc q = true) :
    (rd sc q:ℝ)/rs ≤ radius sc q ∧ radius sc q ≤ ((rd sc q:ℝ)+1)/rs := by
  simp only [goodRadius, Bool.and_eq_true, decide_eq_true_eq] at hq
  obtain ⟨ha,hb⟩ := hq.1.1
  have hs : 0 < (sc:ℝ) := by exact_mod_cast hsc
  have h1 : (rd sc q:ℝ)^2 * (sc * (rootScale:ℝ)) ≤ (lower q:ℝ) * (rs:ℝ)^2 := by
    exact_mod_cast ha
  have h2 : (upper q:ℝ) * (rs:ℝ)^2 ≤ ((rd sc q:ℝ)+1)^2 * (sc * (rootScale:ℝ)) := by
    exact_mod_cast hb
  obtain ⟨hl,hu⟩ := key_bounds q
  have l := h1.trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
  have u := (mul_le_mul_of_nonneg_right hu (sq_nonneg (rs:ℝ))).trans h2
  have lr : (rd sc q:ℝ)^2 * sc ≤ sqKey q * (rs:ℝ)^2 := by
    apply le_of_mul_le_mul_right _ root_pos
    linarith only [l]
  have ur : sqKey q * (rs:ℝ)^2 ≤ ((rd sc q:ℝ)+1)^2 * sc := by
    apply le_of_mul_le_mul_right _ root_pos
    linarith only [u]
  have hp := rs_pos
  have left : ((rd sc q:ℝ)/rs)^2 ≤ sqKey q / sc := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hs]; exact lr
  have right : sqKey q / sc ≤ (((rd sc q:ℝ)+1)/rs)^2 := by
    rw [div_pow, div_le_div_iff₀ hs (by positivity)]; exact ur
  change _ ≤ Real.sqrt (sqKey q / sc) ∧ Real.sqrt (sqKey q / sc) ≤ _
  exact ⟨(Real.le_sqrt (by positivity) ((sq_nonneg _).trans left)).mpr left,
    (Real.sqrt_le_iff.mpr ⟨by positivity,right⟩)⟩

theorem radius_far (hsc : 0 < sc) (hq : goodRadius sc q = true) {t : ℝ}
    (ht : (stop:ℝ) ≤ t) : 1 ≤ radius sc q * t := by
  have h := (radius_bounds hsc hq).1
  simp only [goodRadius, Bool.and_eq_true, decide_eq_true_eq] at hq
  have h0 : (rs:ℝ) ≤ (rd sc q:ℝ) * stop := by exact_mod_cast hq.1.2
  calc
    (1:ℝ) ≤ (rd sc q:ℝ)/rs * stop := by
      rw [div_mul_eq_mul_div, le_div_iff₀ rs_pos,one_mul]; exact h0
    _ ≤ radius sc q * t := mul_le_mul h ht (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

theorem tail_term {w : Weight} (W : Wave) (hw : envelope W 1 ≤ 1) (hsc : 0 < sc)
    (hr : goodRadius sc w.1 = true) (hc : costOK (encode sc w) = true)
    {t : ℝ} (ht : (stop:ℝ) ≤ t) :
    |(w.2:ℝ)*W.J (radius sc w.1*t)| ≤ (tailCost (encode sc w):ℝ) := by
  let k := (tailCost (encode sc w):ℝ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have h0 := radius_far hsc hr ht
  have hd := decay W hw h0
  have c : (w.2.natAbs:ℝ)^2 * rs ≤ k^2*((rd sc w.1:ℝ)*stop) := by
    unfold k
    exact_mod_cast (of_decide_eq_true hc :
      w.2.natAbs^2 * rs ≤ (tailCost (encode sc w))^2 * (rd sc w.1 * stop))
  rw [Nat.cast_natAbs, Int.cast_abs,sq_abs] at c
  have hu : (w.2:ℝ)^2 ≤ k^2 * (radius sc w.1*t) := by
    calc
      _ ≤ k^2 * ((rd sc w.1:ℝ)/rs * stop) := by
        rw [div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ rs_pos]; exact c
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul (radius_bounds hsc hr).1 ht (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
        (sq_nonneg _)
  rw [← sq_le_sq₀ (abs_nonneg _) hk,sq_abs,mul_pow]
  calc
    _ ≤ k^2 * (radius sc w.1*t) * (W.J (radius sc w.1*t))^2 :=
      mul_le_mul_of_nonneg_right hu (sq_nonneg _)
    _ ≤ k^2 := by rw [mul_assoc]; exact mul_le_of_le_one_right (sq_nonneg _) hd

def projected (W : Wave) (sc : Nat) (t : ℝ) (q : Key) :=
  W.J (radius sc q * t)

theorem tail_sum (W : Wave) (hw : envelope W 1 ≤ 1) (hsc : 0 < sc) {ws : List Weight}
    (hr : ∀ w ∈ ws, goodRadius sc w.1 = true)
    (hc : ∀ w ∈ ws, costOK (encode sc w) = true)
    {t : ℝ} (ht : (stop:ℝ) ≤ t) :
    -(((ws.map (encode sc)).map tailCost).sum : ℝ) ≤ action ws (projected W sc t) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have ht1 := (abs_le.mp (tail_term W hw hsc (hr w (by simp)) (hc w (by simp)) ht)).1
    have ht2 := ih (fun x hx => hr x (by simp [hx])) (fun x hx => hc x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,action_cons,projected] at *
    linarith

theorem beyond (W : Wave) (hw : envelope W 1 ≤ 1) {c : Cert} (h : setup c = true)
    {t : ℝ} (ht : (stop:ℝ) ≤ t) : (A:ℝ) ≤ kernel c W.J t := by
  simp only [setup, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hc : ∀ w ∈ c.shells, costOK (encode c.scale w) = true := fun w hw =>
    h.1.1.1.2 _ (List.mem_map.mpr ⟨w,hw,rfl⟩)
  have hcost : (((terms c).map tailCost).sum : ℝ) ≤ -(A:ℝ) := by
    simpa only [Int.cast_natCast,Int.cast_neg] using (Int.cast_le (R:=ℝ)).mpr h.1.1.2
  refine le_trans ?_ (tail_sum W hw h.1.1.1.1.1 h.1.1.1.1.2 hc ht)
  unfold terms at hcost
  linarith

end
end C100a.Radial
