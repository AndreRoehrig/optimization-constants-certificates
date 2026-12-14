import Mathlib.Analysis.SpecialFunctions.Log.Basic
/- A two-coordinate intermediate value theorem, by counting oriented edges of squares. -/
namespace C35b.Rectangle
open Finset
abbrev Colour := Fin 3

def flux (a b : Colour) : ℤ := if a=1 ∧ b=2 then 1 else if a=2 ∧ b=1 then -1 else 0
def high (a : Colour) : ℤ := if a = 2 then 1 else 0

theorem square : ∀ a b c d e : Colour, a ≠ e → b ≠ e → c ≠ e → d ≠ e →
    flux b d - flux a c = flux c d - flux a b := by decide

theorem side : ∀ a b : Colour, a ≠ 0 → b ≠ 0 → flux a b = high b - high a := by decide

theorem edge : ∀ a b e : Colour, e ≠ 0 → a ≠ e → b ≠ e → flux a b = 0 := by decide

theorem grid (n : ℕ) (P : ℕ → ℕ → Colour)
    (left : ∀ j ≤ n, P 0 j = 0)
    (right : ∀ j ≤ n, P n j ≠ 0)
    (bottom : ∀ i ≤ n, P i 0 ≠ 2)
    (top : ∀ i ≤ n, P i n ≠ 1)
    (h : ∀ i < n, ∀ j < n, ∃ a : Colour, P i j ≠ a ∧ P (i+1) j ≠ a ∧
        P i (j+1) ≠ a ∧ P (i+1) (j+1) ≠ a) : False := by
  let v (i j : ℕ) := flux (P i j) (P i (j+1))
  let d (i j : ℕ) := flux (P i j) (P (i+1) j)
  have hz (i j) (hi : i < n) (hj : j < n) : v (i+1) j - v i j = d i (j+1) - d i j := by
    obtain ⟨a,h0,h1,h2,h3⟩ := h i hi j hj
    exact square _ _ _ _ a h0 h1 h2 h3
  have ht (i : ℕ) (hi : i < n) :
      (∑ j ∈ range n, v (i+1) j) = ∑ j ∈ range n, v i j := by
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib]
    have hh := sum_congr (s₁ := range n) rfl (fun j hj => hz i j hi (mem_range.mp hj))
    rw [hh, sum_range_sub (d i)]
    unfold d
    rw [edge _ _ 1 (by decide) (top _ hi.le) (top _ hi),
        edge _ _ 2 (by decide) (bottom _ hi.le) (bottom _ hi), sub_self]
  have hv (i) (hi : i ≤ n) : (∑ j ∈ range n, v i j) = 0 := by
    induction i with
    | zero =>
      refine sum_eq_zero fun j hj => ?_
      unfold v
      rw [left _ (mem_range.mp hj).le,left _ (mem_range.mp hj)]
      rfl
    | succ i ih => rw [ht i hi,ih (by omega)]
  have he : (∑ j ∈ range n, v n j) = high (P n n) - high (P n 0) := by
    rw [← sum_range_sub (fun j => high (P n j))]
    exact sum_congr rfl (fun j hj => side _ _ (right _ (mem_range.mp hj).le)
      (right _ (mem_range.mp hj)))
  have hp : P n n = 2 := (show ∀ a : Colour, a ≠ 0 → a ≠ 1 → a = 2 by decide) _ (right n le_rfl) (top n le_rfl)
  rw [hv n le_rfl, hp] at he
  simp [high,bottom n le_rfl] at he

noncomputable section
open Set
def col (f g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : Colour :=
  if f z < 0 then 0 else if g z ≤ 0 then 1 else 2

def point (a b : ℝ) (n i : ℕ) : ℝ := a + i * ((b-a)/n)

theorem point_bounds {a b : ℝ} (h : a < b) {n : ℕ} (hn : 0 < (n:ℝ)) {i : ℕ}
    (hi : i ≤ n) : point a b n i ∈ Set.Icc a b := by
  have h1 : (i:ℝ) ≤ n := by exact_mod_cast hi
  have hh : 0 ≤ (b-a)/n := div_nonneg (sub_nonneg.mpr h.le) hn.le
  have h2 := mul_le_mul_of_nonneg_right h1 hh
  rw [mul_div_cancel₀ _ hn.ne'] at h2
  unfold point
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩

@[simp] theorem point_zero (a b : ℝ) (n : ℕ) : point a b n 0 = a := by simp [point]
theorem point_n (a b : ℝ) {n : ℕ} (hn : 0 < (n:ℝ)) : point a b n n = b := by
  unfold point; rw [mul_div_cancel₀ _ hn.ne',add_sub_cancel]

theorem point_dist {a b ε : ℝ} (h : a < b) (he : 0 < ε) {n : ℕ} (hn : 0 < (n:ℝ))
    (hsize : (b-a)/ε < n) (i : ℕ) :
    dist (point a b n (i+1)) (point a b n i) < ε := by
  have h1 : (b-a)/n < ε := (div_lt_iff₀ hn).mpr (by linarith [(div_lt_iff₀ he).mp hsize])
  rw [Real.dist_eq, point, point, Nat.cast_add,Nat.cast_one,add_sub_add_left_eq_sub,
    add_mul,one_mul,add_sub_cancel_left,abs_of_pos (div_pos (sub_pos.mpr h) hn)]
  exact h1


theorem root {a b c d : ℝ} (hab : a < b) (hcd : c < d) {f g : ℝ × ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (left : ∀ y ∈ Set.Icc c d, f (a,y) < 0)
    (right : ∀ y ∈ Set.Icc c d, 0 < f (b,y))
    (bottom : ∀ x ∈ Set.Icc a b, g (x,c) ≤ 0)
    (top : ∀ x ∈ Set.Icc a b, 0 ≤ f (x,d) → 0 < g (x,d)) :
    ∃ z ∈ Set.Icc a b ×ˢ Set.Icc c d, f z = 0 ∧ g z = 0 := by
  classical
  by_contra bad
  let U : Set (Set (ℝ × ℝ)) := {s | IsOpen s ∧ ∃ i, ∀ x ∈ s, col f g x ≠ i}
  have ho : ∀ s ∈ U, IsOpen s := fun _ hs => hs.1
  have hcov : Set.Icc a b ×ˢ Set.Icc c d ⊆ ⋃₀ U := by
    intro z hz
    apply mem_sUnion.mpr
    rcases lt_trichotomy (f z) 0 with h|h|h
    · exact ⟨{x | f x < 0},⟨isOpen_lt hf continuous_const,1,fun x hx => by
        simp [col,show f x < 0 from hx]⟩,h⟩
    · have hu : g z ≠ 0 := fun h' => bad ⟨z,hz,h,h'⟩
      rcases hu.lt_or_gt with h'|h'
      · exact ⟨{x | g x < 0}, ⟨isOpen_lt hg continuous_const,2,fun x hx => by
          unfold col; split <;> simp [(show g x < 0 from hx).le]⟩,h'⟩
      · exact ⟨{x | 0 < g x}, ⟨isOpen_lt continuous_const hg,1,fun x hx => by
          unfold col; split <;> simp [not_le.mpr (show 0 < g x from hx)]⟩,h'⟩
    · exact ⟨{x | 0 < f x},⟨isOpen_lt continuous_const hf,0,fun x hx => by
        simp only [col,ite_eq_right (not_lt.mpr (show 0 < f x from hx).le)]
        split <;> decide⟩,h⟩
  obtain ⟨δ,hδ,hcover⟩ := lebesgue_number_lemma_of_metric_sUnion
    (isCompact_Icc.prod isCompact_Icc) ho hcov
  obtain ⟨n,hn⟩ := exists_nat_gt (max ((b-a)/δ) ((d-c)/δ))
  have hn0 : 0 < (n:ℝ) := (div_pos (sub_pos.mpr hab) hδ).trans (max_lt_iff.mp hn).1
  let X := point a b n
  let Y := point c d n
  have hx {i} (hi : i ≤ n) : X i ∈ Set.Icc a b := point_bounds hab hn0 hi
  have hy {i} (hi : i ≤ n) : Y i ∈ Set.Icc c d := point_bounds hcd hn0 hi
  refine grid n (fun i j => col f g (X i,Y j)) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp [col,X,left (Y j) (hy hj)]
  · intro j hj
    simp only [col,X,point_n a b hn0,ite_eq_right (not_lt.mpr (right (Y j) (hy hj)).le)]
    split <;> decide
  · intro i hi
    simp only [col,Y,point_zero,ite_eq_left (bottom (X i) (hx hi))]
    split <;> decide
  · intro i hi
    simp only [col,Y,point_n c d hn0]
    split
    · decide
    · rename_i h
      rw [ite_eq_right (not_le.mpr (top _ (hx hi) (not_lt.mp h)))]
      decide
  · intro i hi j hj
    obtain ⟨s,hs,hs'⟩ := hcover (X i,Y j) ⟨hx hi.le,hy hj.le⟩
    obtain ⟨k,hk⟩ := hs.2
    have dx := point_dist hab hδ hn0 (max_lt_iff.mp hn).1 i
    have dy := point_dist hcd hδ hn0 (max_lt_iff.mp hn).2 j
    exact ⟨k,hk _ (hs' (Metric.mem_ball_self hδ)),hk _ (hs' (by
        rw [Metric.mem_ball,Prod.dist_eq,dist_self]; exact max_lt dx hδ)),
      hk _ (hs' (by rw [Metric.mem_ball,Prod.dist_eq,dist_self]; exact max_lt hδ dy)),
      hk _ (hs' (by rw [Metric.mem_ball,Prod.dist_eq]; exact max_lt dx dy))⟩
end
end C35b.Rectangle
