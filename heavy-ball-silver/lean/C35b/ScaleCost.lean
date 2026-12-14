import C35b.Window
noncomputable section
namespace C35b.Grid
open Finset

def slides (f : ℕ → ℝ) (L k i : ℕ) := ∑ r ∈ range k, f (i+r*L)
theorem slides_step (f : ℕ → ℝ) (L k i) :
    slides f L k (i+L)-slides f L k i = f (i+k*L)-f i := by
  unfold slides
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,sum_range_succ]
    rw [show i+k.succ*L = i+L+k*L by rw [Nat.succ_mul]; omega]
    linarith

def tax : ℝ := (48*pad:ℕ)*10*(16*pad:ℕ)*4 / tolerance
theorem tax_pos : 0 < tax := by unfold tax pad; have := tol_pos; positivity

variable {D : Grid} {A B N i j L : ℕ} {R : ℕ → ℝ}
def Pay (D : Grid) (A B L : ℕ) (c : ℝ) (f : ℕ → ℝ) :=
  Monotone f ∧ (∀ i, 0 ≤ f i ∧ f i ≤ c) ∧
    ∀ i, A ≤ i → i ≤ B → 1 < L*D.mass i (i+L) → 4 ≤ L*(f (i+L)-f i)

theorem per_scale (K : Budget D R A B) (hAB : A ≤ B) (hl : 0 < L) :
    ∃ f, D.Pay A B L (tax*(1+(R B-R A))) f := by
  let f := D.window R A B (span L)
  let k := 48*pad
  let m := 4/(L*tolerance)
  have htol := tol_pos
  have hm : 0 < m := by unfold m; positivity
  have hn : 1 ≤ span L := by unfold span pad; omega
  have h0 := window_range K hAB hn
  refine ⟨fun i => m * slides f L k i,?_,?_,?_⟩
  · intro i j hij
    exact mul_le_mul_of_nonneg_left (sum_le_sum (fun r _ =>
      window_mono K hAB hn (Nat.add_le_add_right hij (r*L)))) hm.le
  · intro i
    constructor
    · exact mul_nonneg hm.le (sum_nonneg fun r _ => (h0 _).1)
    · have hs : slides f L k i ≤ ∑ _r ∈ range k, top R A B (span L) :=
        sum_le_sum fun _ _ => (h0 _).2
      rw [sum_const,card_range,nsmul_eq_mul] at hs
      refine (mul_le_mul_of_nonneg_left hs hm.le).trans (le_of_eq ?_)
      unfold m tax top span k
      push_cast
      field_simp
  · intro i ha hi hd
    rw [← mul_sub,slides_step,show k*L = 3*span L by unfold k span; ring]
    have hh : 4 = (L:ℝ)*(m*tolerance) := by unfold m; field_simp
    exact hh.le.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (fee K hAB hl ha hi hd) hm.le) (by positivity))

end C35b.Grid
