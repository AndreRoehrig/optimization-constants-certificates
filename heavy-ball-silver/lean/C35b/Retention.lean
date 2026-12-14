import C35b.Reduction

/- One-based times simplify the two boundary gaps. The update at time i is the
   element at index i-1 of the predetermined list. -/
noncomputable section
namespace C35b
open Finset

def step (S : List Step) (i : ℕ) := S.getD (i-1) idle
def eta (S : List Step) (i : ℕ) := (step S i).η
def beta (S : List Step) (i : ℕ) := (step S i).β
def retain (S : List Step) (i j : ℕ) : ℝ := ∏ k ∈ Ioc i j, beta S k
def weight (S : List Step) (i : ℕ) : ℝ := ∑ j ∈ Icc i S.length, retain S i j
def force (S : List Step) (i : ℕ) : ℝ := weight S i * eta S i
def total (S : List Step) : ℝ := ∑ i ∈ Icc 1 S.length, force S i
def clip (S : List Step) (i : ℕ) : ℝ := min 1 (eta S i)
def clipped (S : List Step) : ℝ := ∑ i ∈ Icc 1 S.length, weight S i * clip S i

variable (S : List Step) {i j k : ℕ}

theorem eta_pos (i) : 0 ≤ eta S i := (step S i).ηnonneg
theorem beta_pos (i) : 0 ≤ beta S i := (step S i).βnonneg
theorem beta_le (i) : beta S i ≤ 1 := (step S i).βle
theorem clip_pos (i) : 0 ≤ clip S i := le_min zero_le_one (eta_pos S i)
theorem clip_le (i) : clip S i ≤ 1 := min_le_left _ _

@[simp] theorem retain_self (i) : retain S i i = 1 := by simp [retain]

theorem retain_pos (i j) : 0 ≤ retain S i j := prod_nonneg fun t _ => beta_pos S t

theorem retain_le (i j) : retain S i j ≤ 1 := by
  unfold retain
  generalize Ioc i j = U
  induction U using Finset.induction_on with
  | empty => simp
  | @insert t U ht ih =>
    rw [prod_insert ht]
    exact (mul_le_of_le_one_left (prod_nonneg (fun k _ => beta_pos S k)) (beta_le S t)).trans ih

theorem retain_mul (hi : i ≤ j) (hj : j ≤ k) : retain S i j * retain S j k = retain S i k :=
  prod_Ioc_consecutive _ hi hj

theorem weight_pos (i) : 0 ≤ weight S i := sum_nonneg fun j _ => retain_pos S i j

theorem weight_ge (hi : i ≤ S.length) : 1 ≤ weight S i := by
  have h := single_le_sum (f := retain S i) (fun j _ => retain_pos S i j)
    (mem_Icc.mpr ⟨le_refl i,hi⟩)
  rwa [retain_self] at h

theorem weight_le (i : ℕ) (hi : 1 ≤ i) : weight S i ≤ S.length := by
  apply (sum_le_sum (s := Icc i S.length) (fun j _ => retain_le S i j)).trans
  simp
  omega

theorem force_pos (i) : 0 ≤ force S i := mul_nonneg (weight_pos S i) (eta_pos S i)
theorem total_pos : 0 ≤ total S := sum_nonneg fun _ _ => force_pos S _

theorem weight_split (hi : i ≤ j) (hj : j ≤ S.length) :
    weight S i = ∑ k ∈ Ico i j, retain S i k + retain S i j * weight S j := by
  have hs : Icc i S.length = Ico i j ∪ Icc j S.length := by ext; simp; omega
  have hd : Disjoint (Ico i j) (Icc j S.length) := by
    rw [disjoint_left]; intro t; simp; omega
  unfold weight
  rw [hs,sum_union hd,mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun k hk => (retain_mul S hi (mem_Icc.mp hk).1).symm)

/-- Comparison on the suffix where at least half of the original velocity is retained. -/
def LocalCost (S : List Step) (B : ℝ) :=
  ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ S.length → 1/2 ≤ retain S i j →
    ∑ k ∈ Icc i j, clip S k ≤ B

theorem local_suffix {B : ℝ} (hb : 0 ≤ B) (h : LocalCost S B)
    (j : ℕ) (hj : j ≤ S.length) :
    ∑ i ∈ Icc 1 j, retain S i j * clip S i ≤ 2*B := by
  classical
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hz : j = 0
    · subst j; simp; linarith
    have he : ∃ i, 1 ≤ i ∧ i ≤ j ∧ (1:ℝ)/2 ≤ retain S i j :=
      ⟨j, by omega, le_rfl, by rw [retain_self]; norm_num⟩
    let i := Nat.find he
    have hi : 1 ≤ i ∧ i ≤ j ∧ (1:ℝ)/2 ≤ retain S i j := Nat.find_spec he
    have hh : ∑ t ∈ Icc i j, retain S t j * clip S t ≤ B :=
      (sum_le_sum fun t _ => mul_le_of_le_one_left (clip_pos S t) (retain_le S t j)).trans
        (h i j hi.1 hi.2.1 hj hi.2.2)
    by_cases h1 : i = 1
    · rw [h1] at hh; linarith
    let k := i-1
    have hk : 1 ≤ k ∧ k < i ∧ k < j := by unfold k; omega
    have hr : retain S k j < 1/2 := by
      by_contra! hx
      exact Nat.find_min he hk.2.1 ⟨hk.1,hk.2.2.le,hx⟩
    have hsum : ∑ t ∈ Icc 1 k, retain S t j * clip S t =
        retain S k j * ∑ t ∈ Icc 1 k, retain S t k * clip S t := by
      rw [mul_sum]
      refine sum_congr rfl fun t ht => ?_
      rw [← retain_mul S (mem_Icc.mp ht).2 hk.2.2.le]; ring
    have hs : Icc 1 j = Icc 1 k ∪ Icc i j := by ext; simp; unfold k; omega
    have hd : Disjoint (Icc 1 k) (Icc i j) := by
      rw [disjoint_left]; intro t; simp; omega
    rw [hs,sum_union hd,hsum]
    have hprev := ih k hk.2.2 (hk.2.2.le.trans hj)
    linarith [mul_le_mul_of_nonneg_left hprev (retain_pos S k j),
      mul_le_mul_of_nonneg_right hr.le hb]

theorem clipped_le {B : ℝ} (hb : 0 ≤ B) (h : LocalCost S B) :
    clipped S ≤ S.length * (2*B) := by
  let I := Icc 1 S.length
  have hs : clipped S = ∑ j ∈ I, ∑ i ∈ Icc 1 j, retain S i j * clip S i := by
    have he : clipped S = ∑ i ∈ I, ∑ j ∈ I, if i ≤ j then retain S i j * clip S i else 0 := by
      apply sum_congr rfl
      intro i hi
      have ha : 1 ≤ i := (mem_Icc.mp hi).1
      have hx : Icc i S.length = I.filter (fun j => i ≤ j) := by ext; simp [I]; omega
      unfold weight
      rw [hx,sum_mul,sum_filter]
    rw [he,sum_comm]
    apply sum_congr rfl
    intro j hj
    have ha : j ≤ S.length := (mem_Icc.mp hj).2
    rw [← sum_filter]
    have hx : I.filter (fun i => i ≤ j) = Icc 1 j := by ext; simp [I]; omega
    rw [hx]
  rw [hs]
  refine (sum_le_sum fun j hj => local_suffix S hb h j (mem_Icc.mp hj).2).trans ?_
  simp

end C35b
