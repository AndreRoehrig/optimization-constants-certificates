module

public import C85.Match

@[expose] public section
noncomputable section
open Finset
namespace C85
variable {M K : ℕ}

def separation (M K : ℕ) :=
  1 + ∑ s : Slot M K × Bool × Node M K × Node M K,
    |((Net.chartAt s.1 s.2.1).a s.2.2.2 - (Net.chartAt s.1 s.2.1).a s.2.2.1)⁻¹|

theorem sep_one : 1 ≤ separation M K := by unfold separation; simp; positivity

def scaleB (M K : ℕ) (R : ℝ) := 1+(K:ℝ)*(M*R)
def scaleG (M K : ℕ) (R T : ℝ) := separation M K * (T + scaleB M K R) * 4
theorem sb_one {R : ℝ} (hr : 0 ≤ R) : 1 ≤ scaleB M K R := by unfold scaleB; simp; positivity
theorem sg_one {R T : ℝ} (hr : 0 ≤ R) (ht : 0 ≤ T) : 1 ≤ scaleG M K R T := by
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le sep_one ((sb_one hr).trans (le_add_of_nonneg_left ht)))
    (by norm_num)

abbrev Assign (M K : ℕ) := Vertex → Weights M K
def Limited (b : Assign M K) (R : ℝ) := ∀ z j i, |b z j i| ≤ R

namespace Net
variable (P : Net M K)
theorem sep (z : Vertex) (x y : Node M K) :
    |((P.chart z).a y - (P.chart z).a x)⁻¹| ≤ separation M K := by
  unfold separation
  apply le_add_of_nonneg_of_le zero_le_one
  have he := single_le_sum (f := fun s : Slot M K × Bool × Node M K × Node M K =>
    |((chartAt s.1 s.2.1).a s.2.2.2 - (chartAt s.1 s.2.1).a s.2.2.1)⁻¹|)
    (fun _ _ => abs_nonneg _) (mem_univ (P.pos z, z.1, x, y))
  exact he

variable {b : Assign M K} {R T t : ℝ} {N : ℕ}

theorem G_bound (hr : 0 ≤ R) (hb : Limited b R)
    (ht : 0 ≤ T) (hN : ∀ j : ℕ, j + 2 ≤ N → |(j:ℝ)*t| ≤ T)
    (z : Vertex) (m : ℕ) (hm : m ≤ N) (x y : Node M K) :
    |(P.chart z).G t (b z) m x y| ≤ scaleG M K R T ^ m :=
  normal_bound _ _ _ sep_one (sb_one hr) ht (P.sep z) (act_bound hr (hb z)) hN m hm x y

theorem L_bound (hr : 0 ≤ R) (hb : Limited b R)
    (ht : 0 ≤ T) (hN : ∀ j : ℕ, j + 2 ≤ N → |(j:ℝ)*t| ≤ T)
    (z : Vertex) (m : ℕ) (hm : m ≤ N) (y : Node M K) :
    |(P.chart z).L t (b z) m y| ≤ scaleB M K R * scaleG M K R T ^ m :=
  act_bound hr (hb z) _ _ (pow_nonneg (zero_le_one.trans (sg_one hr ht)) _)
    (P.G_bound hr hb ht hN z m hm) y y

def shift (z : Vertex) (m : ℕ) : ℝ := if m = 1 then sig z.1 else 0

def Agree (P : Net M K) (t : ℝ) (b : Assign M K) (m : ℕ) :=
  ∀ z, (P.chart z).L t (b z) m none + shift z m =
    (P.chart (P.parent z)).L t (b (P.parent z)) m (some (P.pos z))

theorem agree_zero (b : Assign M K) (t : ℝ) : P.Agree t b 0 := by
  intro z
  simp only [Chart.L,diagC,normal_zero]
  have hh : prev (P.pos z) ≠ some (P.pos z) := by
    intro e
    have he := ht_prev (P.pos z)
    rw [e] at he
    simp [ht] at he
  simp [act,idMat,shift,hh]

theorem assign (hm : Chart.Many M K) (k : ℕ) (hk : k ≤ K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t : ℝ, |t| ≤ 1 →
    ∃ b : Assign M K, Limited b R ∧ ∀ m, m ≤ k → P.Agree t b m := by
  induction k with
  | zero =>
    refine ⟨0,le_rfl,fun t _ => ⟨fun _ _ _ => 0,fun _ _ _ => by simp, ?_⟩⟩
    intro m h
    exact (Nat.eq_zero_of_le_zero h).symm ▸ P.agree_zero _ t
  | succ k ih =>
    obtain ⟨R,hr,ih⟩ := ih (by omega)
    let j : Fin K := ⟨k,hk⟩
    let T : ℝ := k+1
    have ht : 0 ≤ T := by unfold T; positivity
    let L := scaleB M K R * scaleG M K R T ^ (k+1)
    have hl : 0 ≤ L := mul_nonneg (zero_le_one.trans (sb_one hr))
      (pow_nonneg (zero_le_one.trans (sg_one hr ht)) _)
    let C := L + L + 1
    have hc : 0 ≤ C := by unfold C; positivity
    refine ⟨R+C,add_nonneg hr hc,?_⟩
    intro t h
    obtain ⟨b,hb,hh⟩ := ih t h
    have hN (i : ℕ) (h1 : i + 2 ≤ k + 1) : |(i:ℝ)*t| ≤ T := by
      rw [abs_mul, Nat.abs_cast]
      refine (mul_le_of_le_one_right (by positivity) h).trans ?_
      unfold T
      exact_mod_cast (by omega : i ≤ k+1)
    let f (z : Vertex) (s : ℝ) :=
      let p := P.parent z
      (P.chart p).L t ((P.chart p).adjust t (b p) j s) (k+1) (some (P.pos z)) -
      (P.chart z).L t (b z) (k+1) none - shift z (k+1)
    have hf (z : Vertex) : |f z 0| ≤ C := by
      have hs : |shift z (k+1)| ≤ 1 := by unfold shift sig; split_ifs <;> norm_num
      simp only [f,Chart.adjust_zero]
      exact (abs_sub ..).trans (add_le_add ((abs_sub ..).trans
        (add_le_add (P.L_bound hr hb ht hN _ _ le_rfl _) (P.L_bound hr hb ht hN _ _ le_rfl _))) hs)
    have lip (z : Vertex) (r s : ℝ) : |f z r - f z s| ≤ |r-s|/2 := by
      simp only [f,sub_sub_sub_cancel_right]
      exact (P.chart (P.parent z)).adjust_lip t _ j hm r s _
    obtain ⟨g,hg,he⟩ := settle P.parent f C hf lip
    refine ⟨fun z => (P.chart z).adjust t (b z) j (g z),?_,?_⟩
    · intro z l i
      unfold Chart.adjust addAt
      refine (abs_add_le _ _).trans (add_le_add (hb z l i) ?_)
      split
      · exact ((P.chart z).tune_bound t (b z) j hm (g z) i).trans (by linarith [hg z])
      · simpa
    · intro m hle z
      by_cases hx : m = k+1
      · subst m
        have e := he z
        dsimp only [f] at e
        rw [(P.chart z).adjust_center t (b z) j hm (g z)]
        linarith only [e]
      · have hlt : m < j.val+1 := by change m < k+1; omega
        rw [(P.chart z).adjust_prev t _ _ hm _ _ hlt,
          (P.chart (P.parent z)).adjust_prev t _ _ hm _ _ hlt]
        exact hh m (by omega) z

end Net
end C85
