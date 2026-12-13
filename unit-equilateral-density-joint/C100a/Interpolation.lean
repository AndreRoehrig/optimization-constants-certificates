module

public import C100a.Endpoint
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

namespace C100a.Radial
open Jet
noncomputable section

theorem value_lower (W : Wave) {tbl : Table} (hv : validate tbl = true)
    (hs : tbl.size = Radial.length) {sc : Nat} (hsc : 0 < sc) {ws : List Weight}
    (hr : ∀ w ∈ ws, goodRadius sc w.1 = true)
    {k : Nat} (hk : k ≤ stop*steps) :
    (totalValue tbl (ws.map (encode sc)) k:ℝ)/factor -
        (↑(((ws.map (encode sc)).map fun z => z.2.natAbs).sum : Nat):ℝ) / (4*10^8) ≤
      action ws (projected W sc (arg k)) := by
  induction ws with
  | nil => simp [totalValue]
  | cons w ws ih =>
    have h1 := endpoint_error W hv hs hsc (hr w (by simp)) hk
    have h2 := ih (fun x hx => hr x (by simp [hx]))
    have hm := mul_le_mul_of_nonneg_left h1 (abs_nonneg (w.2:ℝ))
    rw [← abs_mul] at hm
    have hl := (abs_le.mp hm).1
    simp only [totalValue,List.map_cons,List.sum_cons,Int.cast_add,Nat.cast_add,Int.cast_mul,
      encode,action_cons,Nat.cast_natAbs,Int.cast_abs] at h2 ⊢
    rw [add_div, add_div]
    rw [mul_sub, ← mul_div_assoc, ← mul_div_assoc] at hl
    linarith only [h2,hl]

theorem slack_le (W : Wave) {tbl : Table} (hv : validate tbl = true)
    (hs : tbl.size = Radial.length) {c : Cert} (h : setup c = true)
    {k : Nat} (hk : k ≤ stop*steps) :
    (slack tbl (terms c) k : ℝ) / factor ≤ kernel c W.J (arg k) - A := by
  simp only [setup, Bool.and_eq_true, decide_eq_true_eq,List.all_eq_true] at h
  have low := value_lower W hv hs h.1.1.1.1.1 h.1.1.1.1.2 hk
  have sum : (↑(((terms c).map fun z => z.2.natAbs).sum : Nat) : ℝ) ≤ 2 * 10^43 := by
    apply le_trans ((Nat.cast_le (α:=ℝ)).mpr h.2)
    norm_num
  change (totalValue tbl (terms c) k : ℝ)/factor -
    (↑(((terms c).map fun z => z.2.natAbs).sum : Nat):ℝ)/(4*10^8) ≤ kernel c W.J (arg k) at low
  simp only [slack,Int.cast_sub,Int.cast_mul,Int.cast_add,sub_div,
    mul_div_cancel_right₀ _ factor_pos.ne']
  norm_num [guardBand]
  linarith only [low,sum]

def slopeSum (W : Wave) (sc : Nat) (ws : List Weight) (t : ℝ) :=
  action ws (fun q => W.D (radius sc q * t) * radius sc q)

def curvSum (W : Wave) (sc : Nat) (ws : List Weight) (t : ℝ) :=
  action ws (fun q => W.DD (radius sc q * t) * (radius sc q)^2)

theorem diff_sum (W : Wave) (sc : Nat) (ws : List Weight) (t : ℝ) :
    HasDerivAt (fun x => action ws (projected W sc x)) (slopeSum W sc ws t) t ∧
    HasDerivAt (slopeSum W sc ws) (curvSum W sc ws t) t := by
  induction ws with
  | nil =>
    simp only [slopeSum,curvSum,action_nil]
    exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  | cons w ws ih =>
    let r := radius sc w.1
    have h : HasDerivAt (fun x => r*x) r t := by
      simpa using (hasDerivAt_id' t).const_mul r
    have h1 := ((W.hj _).comp t h).const_mul (w.2:ℝ)
    have h2 := (((W.hd _).comp t h).mul_const r).const_mul (w.2:ℝ)
    simp only [mul_assoc, ← pow_two] at h2
    simp only [slopeSum,curvSum,action_cons,projected] at ih ⊢
    exact ⟨h1.add ih.1,h2.add ih.2⟩

theorem curv_sum_le (W : Wave) {sc : Nat} (hsc : 0 < sc) {ws : List Weight}
    (hr : ∀ w ∈ ws, goodRadius sc w.1 = true) (t : ℝ) :
    curvSum W sc ws t ≤ (↑(((ws.map (encode sc)).map second).sum):ℝ)/(rs:ℝ)^2 := by
  induction ws with
  | nil => simp [curvSum]
  | cons w ws ih =>
    have old := ih (fun x hx => hr x (by simp [hx]))
    simp only [curvSum,action_cons,List.map_cons,List.sum_cons,Nat.cast_add] at old ⊢
    rw [add_div]
    refine add_le_add ?_ old
    let r := radius sc w.1
    have u := (radius_bounds hsc (hr w (by simp))).2
    have upper : r^2 ≤ ((rd sc w.1:ℝ)+1)^2 / (rs:ℝ)^2 := by
      rw [← div_pow]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) u _
    have first : |W.DD (r*t) * r^2| ≤ ((rd sc w.1:ℝ)+1)^2 / (rs:ℝ)^2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
      exact (mul_le_of_le_one_left (sq_nonneg _) (W.curve _)).trans upper
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    simp only [encode,second,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
      Nat.cast_natAbs,Int.cast_abs,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left first (abs_nonneg _)

theorem interpolate {f g j : ℝ → ℝ} (df : ∀ x, HasDerivAt f (g x) x)
    (dg : ∀ x, HasDerivAt g (j x) x) {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, j x ≤ C)
    {a b t v : ℝ} (ht : t ∈ Set.Icc a b)
    (ha : C*(b-a)^2/8 ≤ f a - v) (hb : C*(b-a)^2/8 ≤ f b - v) : v ≤ f t := by
  let m := (a+b)/2
  let u := fun x => f x - C/2 * (x-m)^2
  have d1 (x : ℝ) : HasDerivAt u (g x - C*(x-m)) x := by
    convert (df x).sub ((((hasDerivAt_id' x).sub_const m).pow 2).const_mul (C/2)) using 1
    simp; ring
  have d2 (x : ℝ) : HasDerivAt (fun y => g y - C*(y-m)) (j x - C) x := by
    convert (dg x).sub (((hasDerivAt_id' x).sub_const m).const_mul C) using 1; simp
  have conc : ConcaveOn ℝ Set.univ u :=
    concaveOn_of_hasDerivWithinAt2_nonpos (f':=fun x => g x - C*(x-m))
      (f'':=fun x => j x - C) convex_univ
      (fun x _ => (d1 x).continuousAt.continuousWithinAt)
      (fun x _ => (d1 x).hasDerivWithinAt) (fun x _ => (d2 x).hasDerivWithinAt)
      (fun x _ => sub_nonpos.mpr (h x))
  have hmin := conc.min_le_of_mem_Icc (Set.mem_univ _) (Set.mem_univ _) ht
  have l : v ≤ u a := by unfold u m; linarith only [ha]
  have r : v ≤ u b := by unfold u m; linarith only [hb]
  exact ((le_min l r).trans hmin).trans (sub_le_self _ (by positivity))

end
end C100a.Radial
