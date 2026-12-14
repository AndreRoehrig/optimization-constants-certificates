module

public import C85.Arms

@[expose] public section
noncomputable section
open Finset
namespace C85
variable {M K : ℕ}

def addAt (b : Weights M K) (k : Fin K) (f : Fin M → ℝ) : Weights M K :=
  fun j i => b j i + if j = k then f i else 0

namespace Chart
variable (c : Chart M K) (t : ℝ) (b : Weights M K) (k : Fin K) (f : Fin M → ℝ)

local notation "b'" => addAt b k f


theorem centerAct (m : ℕ) (y : Node M K)
    (he : ∀ x, c.G t b' m x y = c.G t b m x y) :
    act b' (c.G t b' m) none y - act b (c.G t b m) none y =
    ∑ i, f i * c.G t b m (some (i,k)) y := by
  simp only [act, addAt, he, add_mul, sum_add_distrib, ite_mul, zero_mul]
  simp

def Stable (m : ℕ) (u : ℝ) : Prop :=
  ∀ x y : Node M K,
   (ht y + m < ht x + (k.val+1) + 1 → c.G t (addAt b k f) m x y = c.G t b m x y) ∧
   (ht y + m = ht x + (k.val+1) + 1 → y ≠ none →
     |c.G t (addAt b k f) m x y - c.G t b m x y| ≤ u)

variable {u : ℝ}
theorem act_stable (hu : 0 ≤ u) (hf : ∀ i, |f i| ≤ u) (m : ℕ)
    (h : c.Stable t b k f m u) (x y : Node M K) :
    (ht y + m < ht x + (k.val+1) →
      act b' (c.G t b' m) x y = act b (c.G t b m) x y) ∧
    (ht y + m = ht x + (k.val+1) → y ≠ none →
      |act b' (c.G t b' m) x y - act b (c.G t b m) x y| ≤ u) := by
  cases x with
  | some s =>
    change (_ < s.2.val + 1 + _ → _) ∧ (_ = s.2.val + 1 + _ → _)
    exact ⟨fun hh => (h (prev s) y).1 (by rw [ht_prev]; omega),
      fun hh => (h (prev s) y).2 (by rw [ht_prev]; omega)⟩
  | none =>
    constructor
    · intro hy
      change ht y + m < 0 + (k.val+1) at hy
      apply sub_eq_zero.mp
      rw [c.centerAct t b k f m y (fun x => (h x y).1 (by omega))]
      exact sum_eq_zero fun i _ => mul_eq_zero_of_right _
        (c.vanish t b _ _ _ (by change _ < k.val+1; omega))
    · intro hy hne
      cases y with
      | none => contradiction
      | some z =>
        change z.2.val+1 + m = 0 + (k.val+1) at hy
        rw [c.centerAct t b k f m (some z) (fun x => (h x _).1
          (by change z.2.val+1 + m < _; omega)), sum_eq_single z.1]
        · rw [abs_mul]
          exact (mul_le_mul (hf _) (c.front_bound t b m _ _
            (by change z.2.val+1 + m = k.val+1; omega)) (abs_nonneg _) hu).trans
              (by rw [mul_one])
        · intro i _ hi
          rw [c.front_other t b m (i,k) z (by dsimp; omega) hi, mul_zero]
        · simp

theorem stable (hu : 0 ≤ u) (hf : ∀ i, |f i| ≤ u) (m : ℕ) (hm : m ≤ k.val+1) :
    c.Stable t b k f m u := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x y
    cases m with
    | zero => simp [G,hu]
    | succ m =>
      have he := c.act_stable t b k f hu hf m (ih m (by omega) (by omega)) x y
      have diff (hxy : ht y + (m+1) ≤ ht x + (k.val+1) + 1) :
          c.G t b' (m+1) x y - c.G t b (m+1) x y =
            (act b' (c.G t b' m) x y - act b (c.G t b m) x y) / (c.a y - c.a x) := by
        have hd := (ih (m-1) (by omega) (by omega) x y).1 (by omega)
        have hs : (∑ i : Fin m, c.G t b' (i.val+1) x y *
            act b' (c.G t b' (m-1-i.val)) y y) =
            ∑ i : Fin m, c.G t b (i.val+1) x y *
            act b (c.G t b (m-1-i.val)) y y := by
          apply sum_congr rfl
          intro i _
          exact congrArg₂ (· * ·) ((ih (i.val+1) (by omega) (by omega) x y).1 (by omega))
            ((c.act_stable t b k f hu hf (m-1-i.val)
              (ih _ (by omega) (by omega)) y y).1 (by omega))
        unfold G at hd hs ⊢
        conv_lhs => lhs; rw [normal]
        conv_lhs => rhs; rw [normal]
        dsimp only
        rw [hd,hs,← sub_div]
        ring
      constructor
      · intro h
        apply sub_eq_zero.mp
        rw [diff h.le, he.1 (by omega), sub_self, zero_div]
      · intro h hn
        rw [diff h.le, abs_div]
        have h1 := c.sep x y (by omega)
        exact (div_le_iff₀ (by linarith)).mpr
          ((he.2 (by omega) hn).trans (le_mul_of_one_le_right hu h1))


def Many (M K : ℕ) := 2 * gap K ^ K ≤ (M : ℝ)

def tune (s : ℝ) (i : Fin M) : ℝ :=
  s / (M:ℝ) / c.G t b (k.val+1) (some (i,k)) none

def adjust (s : ℝ) := addAt b k (c.tune t b k s)

theorem tune_bound (hm : Many M K) (s : ℝ) (i : Fin M) :
    |c.tune t b k s i| ≤ |s| / 2 := by
  have hp : 1 ≤ gap K := by unfold gap; linarith [(Nat.cast_nonneg (α := ℝ) K)]
  have hl := c.front_lower t b (k.val+1) (some (i,k)) rfl
  have hM : 2 ≤ (M:ℝ) := by
    apply le_trans _ hm
    linarith [one_le_pow₀ hp (n := K)]
  have hn : 0 < |c.G t b (k.val+1) (some (i,k)) none| := by
    by_contra! h
    rw [le_antisymm h (abs_nonneg _)] at hl
    linarith
  have hm' := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hp (show k.val+1 ≤ K from k.isLt)) (show (0:ℝ) ≤ 2 by norm_num)).trans hm
  have h2 : 2 ≤ (M:ℝ) * |c.G t b (k.val+1) (some (i,k)) none| := by
    nlinarith [mul_le_mul_of_nonneg_right hm' hn.le]
  rw [tune, abs_div, abs_div, Nat.abs_cast, div_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) h2

theorem adjust_center (hm : Many M K) (s : ℝ) :
    c.L t (c.adjust t b k s) (k.val+1) none =
      c.L t b (k.val+1) none + s := by
  have hm' : (M:ℝ) ≠ 0 := by
    have hp : 0 < 2 * gap K ^ K := by unfold gap; positivity
    exact (hp.trans_le hm).ne'
  have he := c.stable t b k (c.tune t b k s) (by positivity : 0 ≤ |s| / 2)
    (c.tune_bound t b k hm s) (k.val+1) le_rfl
  change act _ _ _ _ = act _ _ _ _ + _
  rw [add_comm _ s, ← sub_eq_iff_eq_add]
  refine (c.centerAct t b k _ _ _ (fun x => (he x none).1 (by simp [ht]))).trans ?_
  have h0 (i : Fin M) : c.G t b (k.val+1) (some (i,k)) none ≠ 0 := by
    intro h
    have hh := c.front_lower t b (k.val+1) (some (i,k)) rfl
    rw [h, abs_zero, zero_mul] at hh
    norm_num at hh
  simp only [tune, div_mul_cancel₀ _ (h0 _), sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel₀ _ hm']

theorem adjust_prev (hm : Many M K) (s : ℝ) (j : ℕ) (hj : j < k.val+1)
    (y : Node M K) :
    c.L t (c.adjust t b k s) j y = c.L t b j y := by
  have hf := c.tune_bound t b k hm s
  have hu : 0 ≤ |s|/2 := by positivity
  exact (c.act_stable t b k _ hu hf j (c.stable t b k _ hu hf j hj.le) y y).1 (by omega)

theorem adjust_lip (hm : Many M K) (r s : ℝ) (y : Slot M K) :
    |c.L t (c.adjust t b k r) (k.val+1) (some y) -
      c.L t (c.adjust t b k s) (k.val+1) (some y)| ≤ |r-s|/2 := by
  have he : c.adjust t b k r = addAt (c.adjust t b k s) k (c.tune t b k (r-s)) := by
    funext j i
    simp only [adjust,addAt,tune]
    split <;> ring
  rw [he]
  have hf := c.tune_bound t b k hm (r-s)
  have hu : 0 ≤ |r-s|/2 := by positivity
  exact (c.act_stable t _ k _ hu hf _ (c.stable t _ k _ hu hf _ le_rfl) (some y) (some y)).2
    rfl (by simp)

@[simp] theorem adjust_zero : c.adjust t b k 0 = b := by
  funext j i; simp [adjust,addAt,tune]

end Chart
end C85
