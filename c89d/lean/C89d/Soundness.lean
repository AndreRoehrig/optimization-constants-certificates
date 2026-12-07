import C89d.Walk
import C89d.Objectives

namespace C89d.Flag
open scoped BigOperators
open Cover Direct
noncomputable section

private theorem eqNat (a b : Word) : (a.toNat == b.toNat) = (a == b) := by
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq,BitVec.toNat_inj]

private theorem empty5 (w : Word) :
    (w.toNat &&& 1023 == 0) = ((~~~w).toNat &&& 1023 == 1023) := by
  change ((w &&& (1023 : Word)).toNat == (0 : Word).toNat) =
      (((~~~w) &&& 1023).toNat == (1023 : Word).toNat)
  rw [eqNat,eqNat]; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; bv_decide

private theorem empty6 (w : Word) :
    (w.toNat &&& 32767 == 0) = ((~~~w).toNat &&& 32767 == 32767) := by
  change ((w &&& (32767 : Word)).toNat == (0 : Word).toNat) =
      (((~~~w) &&& 32767).toNat == (32767 : Word).toNat)
  rw [eqNat,eqNat]; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; bv_decide

theorem ordered_six (d : Data) (w : Word) :
    ordered .six d w = 10^24*blue 6 w + 10^24*blue 6 (~~~w) -
      squares d w.toNat - squares d (~~~w).toNat - 8280981029*4000000000 := by
  have h : (if (w.toNat &&& 32767 == 0 || w.toNat &&& 32767 == 32767) then (1:ℤ) else 0) =
      yes (w.toNat &&& 32767 == 32767) + yes (w.toNat &&& 32767 == 0) := by
    by_cases z : w.toNat &&& 32767 = 0
    · simp [z,yes]
    · simp [z,yes]
  change _ = 10^24*yes (w.toNat &&& 32767 == 32767) + 10^24*yes ((~~~w).toNat &&& 32767 == 32767) - _
      - _ - _
  dsimp only [ordered]; rw [h,← empty6]; ring

theorem ordered_weighted (d : Data) (w : Word) :
    ordered .weighted d w = 10^14*blue 5 (~~~w) + (982563*10^10)*blue 7 w -
      squares d w.toNat - 19779979*1000 := by
  dsimp only [ordered]
  rw [empty5]
  change _ = 10^14*(if (~~~w).toNat &&& 1023 == 1023 then (1:ℤ) else 0) +
    (982563*10^10)*(if w.toNat &&& 2097151 == 2097151 then (1:ℤ) else 0) - squares d w.toNat - 19779979*1000
  ring

theorem colour_ok {V : Type*} {c : V → V → Bool} (hs : ∀ i j, c i j = c j i) : Colour (colour c) := by
  constructor
  · intro i j; cases h : c i j <;> norm_num [colour,h]
  · intro i j; cases h : c i j <;> norm_num [colour,h]
  · intro i j; simp only [colour,hs i j]

variable {V : Type*} [Fintype V]

theorem sample_sub {n : Nat} (w : V → ℝ) (f g : (Fin n → V) → ℝ) :
    sample w (fun v => f v - g v) = sample w f - sample w g := by
  classical simp [sample,mul_sub,Finset.sum_sub_distrib]

def AllSlacks (kind : Hosts.Kind) (d : Data) : Prop := ∀ i : Fin 12346,
   0 ≤ sweep (ordered kind d) Walk.moves (BitVec.ofNat 28 (representatives 8)[i.val]!)

/-- A valid ordered six-clique certificate proves an actual homogeneous
weighted density bound, including on repeated samples. -/
theorem six_from_flags {d : Data} (valid : ValidData d) (slacks : AllSlacks .six d)
    (c : V → V → Bool) (hs : ∀ i j, c i j = c j i) : Pinho66 (colour c) := by
  intro w hw
  have hc := colour_ok hs
  by_cases hm : mass w = 0
  · simpa [hm] using add_nonneg (clique_nonneg hc 6 hw) (clique_nonneg hc.flip 6 hw)
  have hm' : 0 < mass w := lt_of_le_of_ne (mass_nonneg hw) (Ne.symm hm)
  have h := Walk.ordered_expectation hs hw (ordered .six d) slacks
  simp_rw [ordered_six, ← pack_neg hs] at h
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,sample_sub,sample_add,
    sample_mul,sample_constant,blue6_mean c hs,blue6_mean (neg c) (neg_symm hs),colour_neg] at h
  have q := squares_mean c hs hw valid
  have r := squares_mean (neg c) (neg_symm hs) hw valid
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hm')).mp
  unfold six
  linarith only [h,q,r]

theorem weighted_from_flags {d : Data} (valid : ValidData d) (slacks : AllSlacks .weighted d)
    (c : V → V → Bool) (hs : ∀ i j, c i j = c j i) : Weighted57 (colour (neg c)) := by
  intro w hw
  rw [colour_neg,opposite_twice]
  have hc := colour_ok hs
  by_cases hm : mass w = 0
  · simp [hm]; exact mul_nonneg (by norm_num [gamma]) (clique_nonneg hc 7 hw)
  have hm' : 0 < mass w := lt_of_le_of_ne (mass_nonneg hw) (Ne.symm hm)
  have h := Walk.ordered_expectation hs hw (ordered .weighted d) slacks
  simp_rw [ordered_weighted, ← pack_neg hs] at h
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,sample_sub,sample_add,
    sample_mul,sample_constant,blue5_mean (neg c) (neg_symm hs),blue7_mean c hs,colour_neg,pow_one] at h
  have q := squares_mean c hs hw valid
  apply (mul_le_mul_iff_right₀ hm').mp
  unfold flagFloor gamma
  linarith only [h,q]

end
end C89d.Flag
