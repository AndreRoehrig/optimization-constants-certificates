import C35b.Launch
noncomputable section
namespace C35b
open Grid Finset
open scoped RealInnerProductSpace
variable {S : List Step} {l h d a n t : ℕ} {U : ℝ} {i k j : Fin d}
open Real

def bill (S : List Step) :=
  2*log (4*(1+total S))+2*log ((2+total S)*S.length)

theorem bill_nn (hs : 1 ≤ S.length) : 0 ≤ bill S := by
  have ht := total_pos S
  have hl : (1:ℝ) ≤ S.length := by exact_mod_cast hs
  have h1 : 1 ≤ 4*(1+total S) := by linarith
  have h2 := one_le_mul_of_one_le_of_one_le (show 1 ≤ 2+total S by linarith) hl
  unfold bill; linarith [log_nonneg h1,log_nonneg h2]

def levels (n : ℕ) := Nat.log 2 n+1

theorem remainder_cost (M : Attain S l a U) (H : Block S l h) (ha : l ≤ a) (hb : a < h)
    (hw : worst S ≤ 1) (hu : 1 ≤ (2+total S)*S.length*U) :
    ∑ k ∈ Ico (a+1) h, clip S k ≤ 1+levels S.length*(tax*(1+bill S)) := by
  obtain ⟨R,K,hK⟩ := funds M H ha hb hw
  have hn := H.len
  have ht : h-1 ≤ a+2^levels S.length := by
    have hh := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) S.length
    unfold levels; omega
  have hm := full K (by omega) ht
  have hs : 0 < (2+total S)*S.length := pos_of_mul_pos_left (zero_lt_one.trans_le hu) M.pos.le
  have hl := log_nonneg hu
  rw [log_mul hs.ne' M.pos.ne'] at hl
  have hr : R (h-1)-R a ≤ bill S := by unfold bill; linarith
  have hfee := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add_right hr 1) tax_pos.le)
    (Nat.cast_nonneg (α := ℝ) (levels S.length))
  have hf : ∑ k ∈ Ico (a+1) h, clip S k ≤ (grid S l).mass a (h-1) := by
    have he := sum_Ico_add' (clip S) a (h-1) 1
    rw [Nat.sub_add_cancel (by omega)] at he
    rw [← he,Grid.mass]
    refine sum_le_sum fun k _ => min_le_min le_rfl ?_
    change eta S (k+1) ≤ eta S (k+1)/clockRate S l (k+1)
    exact (le_div_iff₀ (rate_pos ..)).mpr (mul_le_of_le_one_right (eta_pos ..) (rate_max ..))
  linarith

theorem Block.cost (H : Block S l h) (hw : worst S ≤ 1) :
    ∑ k ∈ Icc l h, clip S k ≤ 7+levels S.length*(tax*(1+bill S)) := by
  classical
  let i : Fin (dim S) := 0
  let P := starter S l i
  have hp := H.pos
  have ho := H.ord
  have hn := H.len
  have hc : 0 ≤ (levels S.length:ℝ)*(tax*(1+bill S)) :=
    mul_nonneg (by positivity) (mul_nonneg tax_pos.le (by linarith [bill_nn (S := S) (by omega)]))
  have hpre (t) (ht : t ≤ h) (h0 : P.X S t i < 0) : ∑ k ∈ Icc l t, clip S k ≤ 4 :=
    starter.pre_exit H i ht h0
  have hh : ∑ k ∈ Icc l h, clip S k = (∑ k ∈ Icc l (h-1), clip S k)+clip S h := by
    have he : Icc l h = insert h (Icc l (h-1)) := by ext; simp; omega
    rw [he,sum_insert (by simp; omega),add_comm]
  rw [hh]
  by_cases hz : P.X S (h-1) i < 0
  · linarith [hpre _ (by omega) hz,clip_le S h]
  have h0 : ∃ a, l ≤ a ∧ a < h ∧ 0 ≤ P.X S a i := by
    have h1 : l ≤ h-1 := by
      by_contra! hlt
      have he : h-1 = l-1 := by omega
      have hh' : P.X S (l-1) i = -depth S l := starter.start S l i
      rw [he,hh'] at hz; linarith [depth_pos S l]
    exact ⟨_,h1,by omega,not_lt.mp hz⟩
  let a := Nat.find h0
  obtain ⟨ha,hb,he⟩ : l ≤ a ∧ a < h ∧ 0 ≤ P.X S a i := Nat.find_spec h0
  have hneg : P.X S (a-1) i < 0 := by
    by_cases hl : l ≤ a-1
    · by_contra! hh'
      exact Nat.find_min h0 (by omega : a-1 < a) ⟨hl,by omega,hh'⟩
    · rw [show a-1 = l-1 by omega]
      change (starter S l i).X S (l-1) i < 0
      rw [starter.start]; exact neg_neg_of_pos (depth_pos S l)
  obtain ⟨U,M,hU⟩ := starter.init H ha hb.le he
  have hf := remainder_cost M H ha hb hw hU
  have hs : Icc l (h-1) = insert a (Icc l (a-1) ∪ Ico (a+1) h) := by ext; simp; omega
  have hd : Disjoint (Icc l (a-1)) (Ico (a+1) h) := by
    rw [disjoint_left]; intro k; simp; omega
  rw [hs,sum_insert (by simp; omega),sum_union hd]
  linarith [hpre _ (by omega) hneg,clip_le S a,clip_le S h]

end C35b
