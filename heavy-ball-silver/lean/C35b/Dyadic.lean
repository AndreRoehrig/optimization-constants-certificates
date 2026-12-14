import C35b.ScaleCost
noncomputable section
namespace C35b.Grid
open Finset
variable {D : Grid} {A B N i j L : ℕ} {R : ℕ → ℝ}

def upto (D : Grid) (B i j : ℕ) := D.mass i (min j B)
theorem truncate (D : Grid) (B i j) : D.upto B i j ≤ D.mass i j := by
  unfold upto mass
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk; simp at hk ⊢; omega
  · exact fun k _ _ => le_min zero_le_one (D.nn k)

theorem split (D : Grid) (B i L) :
    D.upto B i (i+2*L) = D.upto B i (i+L)+D.upto B (i+L) (i+L+L) := by
  have he : Ico i (min (i+2*L) B) = Ico i (min (i+L) B) ∪ Ico (i+L) (min (i+L+L) B) := by
    ext; simp; omega
  have hd : Disjoint (Ico i (min (i+L) B)) (Ico (i+L) (min (i+L+L) B)) := by
    rw [disjoint_left]; intro k; simp; omega
  unfold upto mass
  rw [he,sum_union hd]

theorem dyadic (K : Budget D R A B) (hAB : A ≤ B) (k : ℕ) :
    ∃ f : ℕ → ℝ, Monotone f ∧ (∀ i, 0 ≤ f i ∧ f i ≤ k*(tax*(1+(R B-R A)))) ∧
      ∀ i, A ≤ i → D.upto B i (i+2^k) ≤ 1/((2^k:ℕ):ℝ)+f (i+2^k)-f i := by
  induction k with
  | zero =>
    refine ⟨fun _ => 0,monotone_const,by simp,?_⟩
    intro i _
    have hh := D.truncate B i (i+1)
    have h1 : Ico i (i+1) = {i} := by ext; simp
    have hx : D.mass i (i+1) ≤ 1 := by simp [mass,h1]
    simpa using hh.trans hx
  | succ k ih =>
    obtain ⟨f,hf,hc,hh⟩ := ih
    let L := 2^k
    have hl : 0 < L := by unfold L; positivity
    obtain ⟨g,hg,hb,hg'⟩ := per_scale K hAB (show 0 < 2*L by omega)
    refine ⟨fun i => f i+g i, hf.add hg,fun i => ⟨add_nonneg (hc i).1 (hb i).1,?_⟩,?_⟩
    · push_cast; linarith [(hc i).2,(hb i).2]
    intro i hi
    rw [pow_succ' 2 k]
    change D.upto B i (i+2*L) ≤ 1/((2*L:ℕ):ℝ)+(f _+g _)-(f _+g _)
    by_cases hm : (2*L:ℕ)*D.upto B i (i+2*L) ≤ 1
    · have ht := (le_div_iff₀' (show (0:ℝ) < (2*L:ℕ) by positivity)).mpr hm
      linarith [hf (Nat.le_add_right i (2*L)),hg (Nat.le_add_right i (2*L))]
    have hi' : i ≤ B := by
      by_contra! ht
      have hx : Ico i (min (i+2*L) B) = ∅ := by ext; simp; omega
      simp [upto,mass,hx] at hm
    have hs := hg' i hi hi' ((lt_of_not_ge hm).trans_le
      (mul_le_mul_of_nonneg_left (D.truncate B i (i+2*L)) (by positivity)))
    have hl' : (0:ℝ) < L := by positivity
    rw [Nat.cast_mul,Nat.cast_ofNat] at hs
    have hfee : 2/(L:ℝ) ≤ g (i+2*L)-g i := (div_le_iff₀' hl').mpr (by linarith)
    rw [D.split,show i+2*L = i+L+L by omega] at *
    have h1 : D.upto B i (i+L) ≤ 1/(L:ℝ)+f (i+L)-f i := hh i hi
    have h2 : D.upto B (i+L) (i+L+L) ≤ 1/(L:ℝ)+f (i+L+L)-f (i+L) := hh _ (by omega)
    linarith [show 2/(L:ℝ) = 1/L + 1/L by ring,show (0:ℝ) ≤ 1/((2*L:ℕ):ℝ) by positivity]

theorem full (K : Budget D R A B) (hAB : A ≤ B) {k : ℕ} (h : B ≤ A+2^k) :
    D.mass A B ≤ 1+k*(tax*(1+(R B-R A))) := by
  obtain ⟨f,_,hf,h1⟩ := dyadic K hAB k
  have hh := h1 A le_rfl
  rw [upto,min_eq_right h] at hh
  have hn : 1/((2^k:ℕ):ℝ) ≤ 1 := one_div_le_one_div_of_le (by norm_num)
    (show (1:ℝ) ≤ (2^k:ℕ) by exact_mod_cast (show 1 ≤ (2:ℕ)^k from one_le_pow₀ (by norm_num)))
    |>.trans (by norm_num)
  linarith [(hf A).1,(hf (A+2^k)).2]

end C35b.Grid
