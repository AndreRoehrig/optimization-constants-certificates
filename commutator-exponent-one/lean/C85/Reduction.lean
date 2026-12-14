module

public import C85.Lift

@[expose] public section
noncomputable section
namespace C85
open Finset PowerSeries
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M K : ℕ}
namespace Net
variable (P : Net M K) (t : ℝ) (b : Assign M K)

def valAt (a : Bool) (m : ℕ) (z : Vertex) : ℝ :=
  if z.1 = a then (P.chart z).L t (b z) m none
  else (P.chart (P.parent z)).L t (b (P.parent z)) m (some (P.pos z))

theorem val_site (a : Bool) (m j : ℕ) (x : Node M K) :
    P.valAt t b a m (P.site a (j,x)) = (P.chart (a,j)).L t (b (a,j)) m x := by
  cases x with
  | none => simp [valAt,site]
  | some s => cases a <;> simp [valAt,site,parent,pos]

theorem val_match (m : ℕ) (hh : P.Agree t b m) (z : Vertex) :
    P.valAt t b false m z + (if m = 1 then 1 else 0) = P.valAt t b true m z := by
  have h := hh z
  unfold valAt
  cases hb : z.1 <;> simp only [shift,sig,hb] at h ⊢ <;> split_ifs at * <;> simp_all
  linarith

def heightBound (n m : ℕ) : ℝ := if m ≤ n+1 then 1 else m
theorem hB_nonneg (n m : ℕ) : 0 ≤ heightBound n m := by
  unfold heightBound; split <;> positivity

theorem hB_le {n : ℕ} (hn : 0 < n) (m i : ℕ) (hi : i+2 ≤ m) :
    |(i:ℝ) * (n:ℝ)⁻¹| ≤ heightBound n m := by
  have hp : 0 < (n:ℝ) := by positivity
  rw [abs_of_nonneg (by positivity), ← div_eq_mul_inv]
  unfold heightBound
  split
  · exact (div_le_one hp).mpr (by exact_mod_cast (by omega : i ≤ n))
  · exact (div_le_self (by positivity) (by exact_mod_cast hn : (1:ℝ) ≤ n)).trans
      (by exact_mod_cast (by omega : i ≤ m))

end Net

open Net C85.Frame
def cap (M K : ℕ) (R : ℝ) : ℝ :=
  (1 + pile (Node M K)) * (scaleB M K R * scaleG M K R 1)

theorem pile_pos (I : Type) [Fintype I] : 0 ≤ pile I := by unfold pile; positivity

theorem cap_ge {R : ℝ} (hr : 0 ≤ R) :
    1 ≤ cap M K R ∧ pile (Node M K) * scaleB M K R ≤ cap M K R ∧
      pile (Node M K) * scaleG M K R 1 ≤ cap M K R ∧
      scaleB M K R ≤ cap M K R ∧ scaleG M K R 1 ≤ cap M K R := by
  have h1 : 1 ≤ scaleB M K R := sb_one hr
  have h2 : 1 ≤ scaleG M K R 1 := sg_one hr zero_le_one
  have h3 := pile_pos (Node M K)
  have h4 := le_mul_of_one_le_left (zero_le_one.trans h2) h1
  have h5 := le_mul_of_one_le_right (zero_le_one.trans h1) h2
  unfold cap
  have h6 := mul_nonneg h3 (zero_le_one.trans (h1.trans h5))
  rw [add_mul,one_mul]
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    linarith [mul_le_mul_of_nonneg_left h4 h3, mul_le_mul_of_nonneg_left h5 h3]

def Diag (F : Frame H ι) (d : Op H) (a : Vertex → ℝ) :=
  ∀ z i, d (F.vec z i) = (a z:ℂ) • F.vec z i

omit [CompleteSpace H] in
theorem Diag.comm {F : Frame H ι} {d e : Op H} {a b : Vertex → ℝ}
    (hd : Diag F d a) (he : Diag F e b) : Commute d e := by
  apply F.ext
  intro z i
  simp only [mul_apply_eq_comp,hd z i,he z i,map_smul,smul_smul,mul_comm]

theorem reduction [Nontrivial H] (F : Frame H ι) (P : Net M K) (a : Bool)
    {n : ℕ} (hn : 0 < n) {R : ℝ} (hr : 0 ≤ R) {b : Assign M K} (hb : Limited b R)
    {u : Op H} (hu : Diag F u P.label) :
    ∃ (v : Op H) (g l : PowerSeries (Op H)),
      ‖v‖ ≤ cap M K R ∧ coeff 0 g = 1 ∧
      Reduces u v (n:ℝ)⁻¹ g l ∧ Grows n (cap M K R) g ∧
      (∀ m, m ≤ n+1 → ‖coeff m l‖ ≤ cap M K R ^ (m+1)) ∧
      ∀ m, Diag F (coeff m l) (P.valAt (n:ℝ)⁻¹ b a m) := by
  let t := (n:ℝ)⁻¹
  let c (j : ℕ) := P.chart (a,j)
  let I := Node M K
  obtain ⟨hc,hv,hg,hb1,hg1⟩ := cap_ge (M := M) (K := K) hr
  have h0 := zero_le_one.trans (sb_one (M := M) (K := K) hr)
  have hs := zero_le_one.trans (sg_one (M := M) (K := K) hr zero_le_one)
  obtain ⟨v,hv1,hv2⟩ := F.blocks (P.site a) (fun j => act (b (a,j)) (idMat I)) h0
    (fun j x y => by simpa [scaleB] using (act_bound hr (hb (a,j)) (idMat I) 1 zero_le_one
      (by intro x y; simp [idMat]; split <;> simp) x y))
  have eg (m : ℕ) := F.blocks (P.site a) (fun j => (c j).G t (b (a,j)) m)
    (pow_nonneg (zero_le_one.trans (sg_one hr (hB_nonneg n m))) m)
    (fun j => P.G_bound hr hb (hB_nonneg n m) (hB_le hn m) (a,j) m le_rfl)
  choose g g1 g2 using eg
  have el (m : ℕ) := F.diagonal (P.valAt t b a m)
    (mul_nonneg h0 (pow_nonneg (zero_le_one.trans (sg_one hr (hB_nonneg n m))) m))
    (fun z => by
      unfold valAt
      split <;> exact P.L_bound hr hb (hB_nonneg n m) (hB_le hn m) _ m le_rfl _)
  choose l l1 l2 using el
  have gz : g 0 = 1 := by
    apply F.ext
    intro z i
    obtain ⟨⟨j,y⟩,rfl⟩ := (P.site a).surjective z
    simp [g2, Chart.G, idMat]
  refine ⟨v,PowerSeries.mk g,PowerSeries.mk l,hv1.trans hv,by simpa using gz,?_,?_,?_,?_⟩
  · apply red_of _ _ _ _ _ (by simpa using gz)
    intro m
    simp only [coeff_mk]
    apply F.ext
    intro z i
    obtain ⟨⟨j,y⟩,rfl⟩ := (P.site a).surjective z
    exact lift_eq (fun x => F.vec (P.site a (j,x)) i) (c j) t (b (a,j))
      (fun x => by rw [hu _ _,P.at_site]) (fun y => hv2 j y i)
      (fun m y => g2 m j y i) (fun m y => by rw [l2, P.val_site]) m y
  · intro m hm
    rw [coeff_mk]
    cases m with
    | zero => rw [gz,pow_zero,norm_one]
    | succ m =>
      have h := g1 (m+1)
      rw [heightBound,ite_eq_left (by omega),pow_succ,← mul_assoc] at h
      rw [pow_succ]
      exact h.trans (by
        rw [mul_right_comm]
        exact mul_le_mul hg (pow_le_pow_left₀ hs hg1 _) (by positivity) (zero_le_one.trans hc)
          |>.trans (le_of_eq (mul_comm _ _)))
  · intro m hm
    rw [coeff_mk,pow_succ']
    have h := l1 m
    rw [heightBound,ite_eq_left hm] at h
    exact h.trans (mul_le_mul hb1 (pow_le_pow_left₀ hs hg1 _) (by positivity)
      (zero_le_one.trans hc))
  · intro m
    rw [coeff_mk]
    exact l2 m

end C85
