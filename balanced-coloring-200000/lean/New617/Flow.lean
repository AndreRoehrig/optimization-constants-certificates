module

public import Cutoff298.CaseABlocking

@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section

namespace CaseA

variable {X Y : Type*}

/-- The demand with the shortest list goes first. At each step we spend up
to one unit of the unused column capacity. A bound on every limit suffices. -/
theorem load_by_prefix (A : Finset X) (C : Finset Y) (B : X → Finset Y)
    (key : X → ℝ) {m d : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d)
    (inc : ∀ x ∈ A, B x ⊆ C)
    (limit : ∀ x ∈ A, ((A.filter fun y => key y ≤ key x).card : ℝ)
      ≤ d + m * (B x).card) :
    ∃ w : X → Y → ℝ, (∀ x y, 0 ≤ w x y) ∧
      (∀ x ∈ A, ∀ y, y ∉ B x → w x y = 0) ∧
      (∀ x ∈ A, ∑ y ∈ C, w x y ≤ 1) ∧
      (∀ y ∈ C, ∑ x ∈ A, w x y ≤ m) ∧
      ∑ x ∈ A, (1 - ∑ y ∈ C, w x y) ≤ d := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|ne
    · exact ⟨fun _ _ => 0, by simp [hm, hd]⟩
    obtain ⟨x,hx,top⟩ := A.exists_max_image key ne
    let F := A.erase x
    have sub : F ⊆ A := erase_subset x _
    obtain ⟨u,un,uz,ur,uc,ud⟩ := ih F (erase_ssubset hx) (fun z hz => inc z (sub hz))
      (fun z hz => le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub)))
        (limit z (sub hz)))
    let R := fun y => if y ∈ B x then m - ∑ z ∈ F, u z y else 0
    have rn (y) : 0 ≤ R y := by
      dsimp [R]; split
      · exact sub_nonneg.mpr (uc _ (inc _ hx ‹_›))
      exact le_rfl
    let h := max (1:ℝ) (∑ y ∈ C, R y)
    have h1 : 1 ≤ h := le_max_left ..
    have hp : 0 < h := zero_lt_one.trans_le h1
    let w := fun z y => if z = x then R y / h else u z y
    have orig (z) (hz : z ∈ F) (y) : w z y = u z y := ite_eq_right (ne_of_mem_erase hz)
    have eq (y) : w x y = R y / h := ite_eq_left rfl
    have ins : A = insert x F := (insert_erase hx).symm
    have fresh : x ∉ F := notMem_erase _ _
    refine ⟨w,?_,?_,?_,?_,?_⟩
    · intro z y
      dsimp [w]; split
      · exact div_nonneg (rn _) hp.le
      exact un _ _
    · intro z hz y hy
      by_cases e : z = x
      · subst z; simp [eq, R, hy]
      exact (ite_eq_right e : w z y = u z y).trans (uz _ (mem_erase.mpr ⟨e,hz⟩) y hy)
    · intro z hz
      by_cases e : z = x
      · subst z
        simp only [eq, ← sum_div]
        exact (div_le_iff₀ hp).mpr (by rw [one_mul];exact le_max_right ..)
      simpa only [w,ite_eq_right e] using ur _ (mem_erase.mpr ⟨e,hz⟩)
    · intro y hy
      rw [ins,sum_insert fresh,eq,sum_congr rfl (fun z hz => orig z hz y)]
      have r := div_le_self (rn y) h1
      have cap : R y ≤ m - ∑ z ∈ F, u z y := by
        dsimp [R];split
        · exact le_rfl
        exact sub_nonneg.mpr (uc y hy)
      exact (le_sub_iff_add_le).mp (r.trans cap)
    · rw [ins,sum_insert fresh]
      rw [sum_congr (s₁ := F) (s₂ := F) (g := fun z => 1 - ∑ y ∈ C, u z y) rfl
        (fun z hz => by simp only [orig z hz])]
      simp only [eq, ← sum_div]
      by_cases e : (1:ℝ) ≤ ∑ y ∈ C, R y
      · rw [show h = ∑ y ∈ C, R y from max_eq_right e, div_self (zero_lt_one.trans_le e).ne']
        simpa using ud
      rw [show h = 1 from max_eq_left (le_of_not_ge e), div_one]
      have cap := limit x hx
      rw [filter_true_of_mem top,ins,card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one] at cap
      have bound : (B x).card * m - ∑ z ∈ F, ∑ y ∈ C, u z y ≤ ∑ y ∈ C, R y := by
        have uptake : (∑ y ∈ B x, ∑ z ∈ F, u z y) ≤ ∑ y ∈ C, ∑ z ∈ F, u z y :=
          sum_le_sum_of_subset_of_nonneg (inc x hx) (fun _ _ _ => sum_nonneg fun _ _ => un _ _)
        have cut : C.filter (· ∈ B x) = B x := by
          ext y
          simp [and_iff_right_of_imp (show y ∈ B x → y ∈ C from fun ht => inc x hx ht)]
        simp only [R, ← sum_filter, cut, sum_sub_distrib, sum_const, nsmul_eq_mul]
        rw [sum_comm (s:=F) (t:=C)]
        exact sub_le_sub_left uptake _
      simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at ud ⊢
      linarith only [bound,cap]
end CaseA
