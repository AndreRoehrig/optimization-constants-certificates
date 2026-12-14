import C35b.Starter
noncomputable section
namespace C35b
open Grid Finset
open scoped RealInnerProductSpace
variable {S : List Step} {l h d a n t : ℕ} {U : ℝ} {i k j : Fin d}

theorem Block.velocity (H : Block S l h) (P : Chain d i)
    (ha : l ≤ a) (ht : a ≤ t) (hh : t ≤ h) : P.V S a i ≤ 2*P.V S t i := by
  have hv := (P.motion S i a).vel ht
  have hu : ∑ k ∈ Ioc a t, eta S k * retain S k t * P.g (P.X S (k-1)) i ≤ 0 :=
    sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (eta_pos ..) (retain_pos ..)) (P.push _)
  dsimp only at hv
  linarith [mul_le_mul_of_nonneg_right (H.kept ha ht hh) (P.forward S a)]

namespace starter
variable (H : Block S l h) (i : Fin d)
include H

theorem pre_exit (ht : t ≤ h) (hn : (starter S l i).X S t i < 0) :
    ∑ k ∈ Icc l t, clip S k ≤ 4 := by
  let P := starter S l i
  by_cases hh : t < l
  · rw [Icc_eq_empty_of_lt hh,sum_empty]; norm_num
  have hl := H.pos
  have h1 : 1 ≤ t := by omega
  have he : Icc l t = Ioc (l-1) t := by ext; simp; omega
  let z := -P.X S (t-1) i
  have hz : 0 < z := neg_pos.mpr ((P.mono S (Nat.sub_le t 1)).trans_lt hn)
  have ht' : P.V S t i ≤ z := by
    have hd := P.drift S i (t-1)
    rw [Nat.sub_add_cancel h1] at hd
    change P.X S t i < 0 at hn
    unfold z; linarith
  have hi (k) (hk : k ∈ Ioc (l-1) t) : clip S k*(z/4) ≤
      -(eta S k*retain S k t * P.g (P.X S (k-1)) i) := by
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hk
    have hx : -P.X S (k-1) i ≤ depth S l := by
      have hx' : P.X S (l-1) i ≤ P.X S (k-1) i := P.mono S (by omega)
      have hh' : P.X S (l-1) i = -depth S l := start S l i
      linarith
    have hy : z ≤ -P.X S (k-1) i := neg_le_neg (P.mono S (by omega))
    have hg : P.g (P.X S (k-1)) i = -((-P.X S (k-1) i)/2) := by
      rw [show P.g (P.X S (k-1)) i = -(capGrad (depth S l) (-P.X S (k-1) i)/2)
        from push S l i (k-1),capGrad,max_eq_right (hz.le.trans hy),min_eq_right hx]
    rw [hg]
    have hm := mul_le_mul (show clip S k ≤ eta S k from min_le_right _ _)
      (H.kept (by omega) hhi ht) (by norm_num) (eta_pos ..)
    linarith [mul_le_mul hm hy hz.le (mul_nonneg (eta_pos S k) (retain_pos S k t))]
  have hs := sum_le_sum hi
  rw [← sum_mul,sum_neg_distrib] at hs
  have hv := (P.motion S i (l-1)).vel (show l-1 ≤ t by omega)
  dsimp only at hv
  rw [he]
  apply le_of_mul_le_mul_right _ hz
  linarith [mul_nonneg (retain_pos S (l-1) t) (P.forward S (l-1))]

theorem escape (ha : l ≤ a) (hb : a ≤ h) (he : 0 ≤ (starter S l i).X S a i) :
    1 ≤ (2+total S)*S.length*(starter S l i).V S a i := by
  let P := starter S l i
  have hl := H.pos
  have hp := H.len
  have h1 (t) (ht : l-1 ≤ t) (hu : t ≤ a) :
      P.X S t i ≤ -depth S l + (t:ℝ)*(2*P.V S a i) := by
    induction t,ht using Nat.le_induction with
    | base =>
      have hs : P.X S (l-1) i = -depth S l := start S l i
      rw [hs]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity)
        (mul_nonneg (by norm_num) (P.forward S a)))
    | succ t ht ih =>
      rw [P.drift]
      push_cast
      linarith [ih (by omega),H.velocity P (by omega : l ≤ t+1) hu hb]
  have hn : depth S l ≤ S.length*(2*P.V S a i) := by
    change 0 ≤ P.X S a i at he
    have hv : (a:ℝ) ≤ S.length := by exact_mod_cast hb.trans hp
    linarith [h1 a (by omega) le_rfl,mul_le_mul_of_nonneg_right hv
      (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (P.forward S a))]
  have hs := charge_le_total S (by omega : l-1 ≤ S.length)
  have hd : 0 < 2+charge S 0 (l-1) := by linarith [charge_pos S 0 (l-1)]
  rw [depth,div_le_iff₀ hd] at hn
  change 1 ≤ (2+total S)*S.length*P.V S a i
  linarith [mul_le_mul_of_nonneg_left hs (mul_nonneg (Nat.cast_nonneg S.length) (P.forward S a))]

theorem init (ha : l ≤ a) (hb : a ≤ h) (he : 0 ≤ (starter S l (0 : Fin (dim S))).X S a 0) :
    ∃ U, Attain S l a U ∧ 1 ≤ (2+total S)*S.length*U := by
  let i : Fin (dim S) := 0
  let P := starter S l i
  have hs : 1 ≤ (2+total S)*S.length*P.V S a i := escape H i ha hb he
  have hn : 0 < P.V S a i := pos_of_mul_pos_right (zero_lt_one.trans_le hs)
    (mul_nonneg (by linarith [total_pos S]) (by positivity))
  let U := P.V S a i/clockRate S l a
  have hr := rate_pos S l a
  have hu : P.V S a i ≤ U := le_div_iff₀ hr |>.mpr (mul_le_of_le_one_right hn.le (rate_max ..))
  refine ⟨U,⟨i,P,⟨?_,Nat.zero_le _,hn.trans_le hu,he,?_,?_⟩⟩,
    hs.trans (mul_le_mul_of_nonneg_left hu (mul_nonneg (by linarith [total_pos S]) (by positivity)))⟩
  · exact ⟨fun j hj => ⟨basis_other hj.ne' _,fun x => basis_other hj.ne' _⟩⟩
  · change basis i (-(capGrad (depth S l) (-P.X S a i)/2)) = 0
    simp [capGrad_zero (depth_pos S l).le (neg_nonpos.mpr (show 0 ≤ P.X S a i from he))]
  · have hx : P.V S a = basis i (P.V S a i) := axis S l i a
    rw [hx]
    ext j
    by_cases he : j = i
    · subst j; simp [U,mul_div_cancel₀ _ hr.ne']
    · simp [basis_other he]
end starter
end C35b
