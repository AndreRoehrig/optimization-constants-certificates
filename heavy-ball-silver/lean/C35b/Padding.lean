import C35b.Capacity
import Mathlib.Analysis.MeanInequalitiesPow
noncomputable section
namespace C35b.Selection
open Finset HeavyBallLowerBound Real
variable {g a : Seq} {c t K M : ℝ} {l r j : ℕ} {S : Sel}

theorem nu_le (hc : 0 < c) : capacityNu c ≤ 1 := by
  have h : (1:ℝ) ≤ √(1+c) := by
    simpa using sqrt_le_sqrt (le_add_of_nonneg_right (a := (1:ℝ)) hc.le)
  have h2 : (2:ℝ) ≤ 1 + √(1+c) := by linarith
  apply (div_le_one (log_pos (show 1 < 1 + √(1+c) by linarith))).mpr
  exact log_le_log (by norm_num) h2

def last (g a : Seq) (l r : ℕ) (S : Sel) := seg g a (prev l S r) r

def gain (c : ℝ) (g a : Seq) (l : ℕ) (S : Sel) :=
  (∏ j ∈ S, a j / c) / ∏ j ∈ S, seg g a (prev l S j) j

theorem pay_eq (c : ℝ) (g a : Seq) (hs : Valid l r S) :
    pay c g a l r S = gain c g a l S / last g a l r S := by
  have hr : r ∉ S := fun h => lt_irrefl _ (bounds hs h).2
  unfold pay gain last edges
  rw [prod_insert hr,div_div,mul_comm (seg _ _ _ _)]

theorem last_pos (hg : Positive g) (ha : Nonnegative a) (hl : l < r) (S : Sel) :
    0 < last g a l r S := seg_pos hg ha (prev_lt hl S)

theorem last_ge_one (hg : ∀ j, 1 ≤ g j) (ha : Nonnegative a) (hl : l < r) (S : Sel) :
    1 ≤ last g a l r S := by
  let i := prev l S r
  have hi : i < r := prev_lt hl S
  have hx : g i ≤ ∑ k ∈ Ico i r, g k :=
    single_le_sum (fun k _ => zero_le_one.trans (hg k)) (mem_Ico.mpr ⟨le_rfl,hi⟩)
  exact (hg i).trans (hx.trans (le_add_of_nonneg_right (sum_nonneg fun k _ => ha k)))

theorem pad_seg (g a : Seq) (hl : l < r) (t : ℝ) :
    seg (bump g (r-1) t) a l r = seg g a l r + t := by
  have hh : r-1 ∈ Ico l r := mem_Ico.mpr (by omega)
  simp [seg,bump,sum_add_distrib,hh,add_right_comm]

theorem pad_pay (c : ℝ) (g a : Seq) (hl : l < r) (hs : Valid l r S) (t : ℝ) :
    pay c (bump g (r-1) t) a l r S = gain c g a l S / (last g a l r S + t) := by
  have he : gain c (bump g (r-1) t) a l S = gain c g a l S := by
    unfold gain
    congr 1
    refine prod_congr rfl ?_
    intro j hj
    have hn : r-1 ∉ Ico (prev l S j) j := by
      have := bounds hs hj
      simp; omega
    simp [seg,bump,sum_add_distrib,hn]
  rw [pay_eq _ _ _ hs, he, last, last, pad_seg g a (prev_lt hl S)]

theorem pad_cap (hc : 0 < c) (hg : Positive g) (hl : l < r) :
    cap c (bump g (r-1) (cap c g l r)) l r ≤ 2 ^ (capacityNu c)⁻¹ * cap c g l r := by
  let d := cap c g l r
  have hd : 0 < d := cap_pos c hg hl
  have hg' (i) : 0 < bump g (r-1) d i := by
    unfold bump
    exact add_pos_of_pos_of_nonneg (hg i) (by split <;> positivity)
  have hsum : mass c (bump g (r-1) d) l r ≤
      ∑ i ∈ Ico l r, (g i ^ capacityNu c + if i = r-1 then d ^ capacityNu c else 0) := by
    apply sum_le_sum
    intro i _
    by_cases hi : i = r-1
    · simp only [bump,ite_eq_left hi]
      exact rpow_add_le_add_rpow (hg i).le hd.le (nu_pos hc).le (nu_le hc)
    · simp [bump,hi]
  have hh : r-1 ∈ Ico l r := mem_Ico.mpr (by omega)
  rw [sum_add_distrib, sum_ite_eq' _ (r-1), ite_eq_left hh,show d ^ capacityNu c =
      mass c g l r from cap_pow hc hg hl] at hsum
  have he := rpow_le_rpow (mass_pos c hg' hl).le hsum (inv_pos.mpr (nu_pos hc)).le
  change _ ≤ (mass c g l r + mass c g l r) ^ (capacityNu c)⁻¹ at he
  rw [← two_mul,mul_rpow (by norm_num) (mass_pos c hg hl).le] at he
  exact he

def Witness (c K M : ℝ) (g a : Seq) (l r : ℕ) : Prop :=
  ∀ S, Valid l r S → K * gain c g a l S ^ 2 ≤ M * last g a l r S

theorem payoff (hc : 0 < c) (hg : Positive g) (ha : Nonnegative a) (hl : l < r)
    (hK : 0 < K) (hw : Witness c K M g a l r) :
    4*K ≤ M * (2 ^ (capacityNu c)⁻¹)^2 * cap c g l r := by
  let d := cap c g l r
  let A : ℝ := 2 ^ (capacityNu c)⁻¹
  have hd : 0 < d := cap_pos c hg hl
  have hA : 0 < A := by unfold A; positivity
  let b := bump g (r-1) d
  have hb : Positive b := by
    intro i
    exact add_pos_of_pos_of_nonneg (hg i) (by split <;> positivity)
  have hp : 1 ≤ peak c b a l r * (A*d) :=
    (capacity hc hb ha hl).trans
      (mul_le_mul_of_nonneg_left (pad_cap hc hg hl) (peak_pos c hb ha hl).le)
  obtain ⟨S, hs, he⟩ := peak_exists c b a l r
  have hp' : pay c b a l r S = gain c g a l S / (last g a l r S + d) :=
    pad_pay c g a hl hs d
  have hx := last_pos hg ha hl S
  rw [he,hp', div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul] at hp
  have hh := hw S hs
  have hz := pow_le_pow_left₀ (add_pos hx hd).le hp 2
  have heq : 4*K*(last g a l r S * d) ≤ M*A^2*d * (last g a l r S * d) := by
    have h1 : 4 * (last g a l r S * d) ≤ (last g a l r S + d)^2 := by
      nlinarith [sq_nonneg (last g a l r S - d)]
    linarith [mul_le_mul_of_nonneg_left (h1.trans hz) hK.le,
      mul_le_mul_of_nonneg_right hh (sq_nonneg (A*d))]
  exact le_of_mul_le_mul_right heq (mul_pos hx hd)


theorem mass_le_sum (hc : 0 < c) (hg : ∀ j, 1 ≤ g j) (l r : ℕ) :
    mass c g l r ≤ ∑ i ∈ Ico l r, g i := by
  apply sum_le_sum
  intro i _
  simpa using Real.rpow_le_rpow_of_exponent_le (hg i) (nu_le hc)

theorem weight_cap (hc : 0 < c) (hg : ∀ j, 1 ≤ g j) (ha : Nonnegative a)
    (hl : l < j) (hr : j < r) (hK : 0 < K) (hw : Witness c K M g a l r)
    (hM : M ≤ 1) (hk : K ≤ 1) :
    a j ≤ c/K * cap c g l r ^ 2 := by
  have hg' : Positive g := fun i => zero_lt_one.trans_le (hg i)
  have hlr := hl.trans hr
  have hd := cap_pos c hg' hlr
  have hp := peak_pos c hg' ha hlr
  have hb : peak c g a l r ≤ 1 / K := by
    obtain ⟨S,hs,he⟩ := peak_exists c g a l r
    rw [he,pay_eq _ _ _ hs] at hp ⊢
    have hx := last_pos hg' ha hlr S
    have hx' := last_ge_one hg ha hlr S
    have hb := (hw S hs).trans (mul_le_of_le_one_left hx.le hM)
    rw [div_le_div_iff₀ hx hK, one_mul]
    by_contra! hh
    have h1 := mul_lt_mul_of_pos_right hh (pos_of_mul_pos_left (hx.trans hh) hK.le)
    have hh' : 1 < gain c g a l S := by
      by_contra! h'
      exact (not_le.mpr (hx'.trans_lt hh)) ((mul_le_of_le_one_left hK.le h').trans hk)
    nlinarith [mul_lt_mul_of_pos_right hh' hx]
  by_contra! hh
  have ha' : 1 ≤ peak c g a l j * cap c g l j := capacity hc hg' ha hl
  have hb' : 1 ≤ peak c g a j r * cap c g j r := capacity hc hg' ha hr
  have hm1 := mass_pos c hg' hl
  have hm2 := mass_pos c hg' hr
  have nx := (inv_pos.mpr (nu_pos hc)).le
  have hd1 : cap c g l j ≤ cap c g l r := by
    unfold cap; rw [mass_split c g hl hr]
    exact rpow_le_rpow hm1.le (le_add_of_nonneg_right hm2.le) nx
  have hd2 : cap c g j r ≤ cap c g l r := by
    unfold cap; rw [mass_split c g hl hr]
    exact rpow_le_rpow hm2.le (le_add_of_nonneg_left hm1.le) nx
  have hprod := one_le_mul_of_one_le_of_one_le
    (ha'.trans (mul_le_mul_of_nonneg_left hd1 (peak_pos c hg' ha hl).le))
    (hb'.trans (mul_le_mul_of_nonneg_left hd2 (peak_pos c hg' ha hr).le))
  have hv := mul_le_mul_of_nonneg_right ((split_le c g a hl hr).trans hb)
    (mul_pos hc (sq_pos_of_pos hd)).le
  have hex : a j ≤ c / K * cap c g l r ^ 2 := by
    apply le_trans (le_mul_of_one_le_right (ha j) hprod)
    convert hv using 1
    · field_simp
    · ring
  exact not_le.mpr hh hex

end C35b.Selection
