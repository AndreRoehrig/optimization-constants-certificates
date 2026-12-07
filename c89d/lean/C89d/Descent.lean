import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Weighted clique counts on a finite vertex space, with replacement.
The recursion exposes the first vertex and restricts the remaining weights
to its neighbourhood. Vertex weights need not sum to one. -/
namespace C89d
open scoped BigOperators
variable {V : Type*} [Fintype V]

def mass (w : V → ℝ) : ℝ := ∑ x, w x
def Nonneg (w : V → ℝ) : Prop := ∀ x, 0 ≤ w x
def nbr (w : V → ℝ) (c : V → V → ℝ) (x : V) : V → ℝ := fun y => w y * c x y
def opposite (c : V → V → ℝ) : V → V → ℝ := fun x y => 1 - c x y

structure Colour (c : V → V → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ c x y
  le_one : ∀ x y, c x y ≤ 1
  symm : ∀ x y, c x y = c y x

omit [Fintype V] in
theorem Colour.flip {c : V → V → ℝ} (h : Colour c) : Colour (opposite c) :=
  ⟨fun x y => sub_nonneg.mpr (h.le_one x y),
   fun x y => sub_le_self _ (h.nonneg x y),
   fun x y => congrArg (fun t : ℝ => 1-t) (h.symm x y)⟩

omit [Fintype V] in
@[simp] theorem opposite_twice (c : V → V → ℝ) : opposite (opposite c) = c := by
  funext x y
  simp [opposite]

def clique (c : V → V → ℝ) : ℕ → (V → ℝ) → ℝ
  | 0, _ => 1
  | k + 1, w => ∑ x, w x * clique c k (nbr w c x)

omit [Fintype V] in
theorem nbr_nonneg {c : V → V → ℝ} {w : V → ℝ} (hc : Colour c) (hw : Nonneg w) (x : V) :
    Nonneg (nbr w c x) := fun y => mul_nonneg (hw y) (hc.nonneg x y)

theorem mass_nonneg {w : V → ℝ} (h : Nonneg w) : 0 ≤ mass w :=
  Finset.sum_nonneg fun x _ => h x

theorem clique_nonneg {c : V → V → ℝ} (hc : Colour c) (k : ℕ) :
    ∀ {w : V → ℝ}, Nonneg w → 0 ≤ clique c k w := by
  induction k with
  | zero => simp [clique]
  | succ k ih =>
    intro w hw
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (ih (nbr_nonneg hc hw x))

theorem clique_mono {c : V → V → ℝ} (hc : Colour c) (k : ℕ) :
    ∀ {w u : V → ℝ}, Nonneg w → (∀ x, w x ≤ u x) → clique c k w ≤ clique c k u := by
  induction k with
  | zero => simp [clique]
  | succ k ih =>
    intro w u hw hwu
    apply Finset.sum_le_sum
    intro x _
    apply mul_le_mul (hwu x) _ (clique_nonneg hc k (nbr_nonneg hc hw x)) ((hw x).trans (hwu x))
    exact ih (nbr_nonneg hc hw x) (fun y => mul_le_mul_of_nonneg_right (hwu y) (hc.nonneg x y))

theorem mass_split (w : V → ℝ) (c : V → V → ℝ) (x : V) :
    mass (nbr w c x) + mass (nbr w (opposite c) x) = mass w := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by simp [nbr, opposite]; ring

theorem mass_nbr_le {w : V → ℝ} {c : V → V → ℝ} (hw : Nonneg w) (hc : Colour c) (x : V) :
    mass (nbr w c x) ≤ mass w := by
  exact Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (hw y) (hc.le_one x y)

/-- In the cross term it suffices that the external vertex is an opposite-colour
neighbour of the first clique vertex. Drop its requirements at the other vertices. -/
theorem cross_le {c d : V → V → ℝ} (hc : Colour c) (hd : Colour d) (k : ℕ)
    {w : V → ℝ} (hw : Nonneg w) :
    ∑ x, w x * clique c (k+1) (nbr w d x) ≤
      ∑ y, w y * mass (nbr w d y) * clique c k (nbr w c y) := by
  calc
    _ = ∑ x, ∑ y, w x * ((w y * d x y) * clique c k (nbr (nbr w d x) c y)) := by
      simp only [clique, Finset.mul_sum, nbr]
    _ ≤ ∑ x, ∑ y, w x * ((w y * d x y) * clique c k (nbr w c y)) := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      apply mul_le_mul_of_nonneg_left _ (hw x)
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw y) (hd.nonneg x y))
      apply clique_mono hc k (nbr_nonneg hc (nbr_nonneg hd hw x) y)
      intro z
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hw z) (hd.le_one x z)) (hc.nonneg y z)
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [mass, Finset.mul_sum, Finset.sum_mul, nbr]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hd.symm x y]
      ring

/-- Budget the own-colour and opposite-neighbour terms together. -/
theorem colour_budget {c : V → V → ℝ} (hc : Colour c) (k e : ℕ) {w : V → ℝ} (hw : Nonneg w) :
    ∑ x, w x * (mass (nbr w c x)^(e+1) * clique c k (nbr w c x) +
      mass (nbr w (opposite c) x)^e * clique c (k+1) (nbr w (opposite c) x)) ≤
    mass w ^ (e+1) * clique c (k+1) w := by
  let p := fun x => mass (nbr w c x)
  let q := fun x => mass (nbr w (opposite c) x)
  let u := fun x => clique c k (nbr w c x)
  let v := fun x => clique c (k+1) (nbr w (opposite c) x)
  have ep (x) : p x ^ (e+1) ≤ mass w ^ e * p x := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mass_nonneg (nbr_nonneg hc hw x))
      (mass_nbr_le hw hc x) e) (mass_nonneg (nbr_nonneg hc hw x))
  have eq' (x) : q x ^ e ≤ mass w ^ e :=
    pow_le_pow_left₀ (mass_nonneg (nbr_nonneg hc.flip hw x)) (mass_nbr_le hw hc.flip x) e
  change ∑ x, w x * (p x ^ (e+1) * u x + q x ^ e * v x) ≤ _
  calc
    _ ≤ ∑ x, w x * ((mass w ^ e * p x) * u x + mass w ^ e * v x) := by
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (hw x)
      · exact mul_le_mul_of_nonneg_right (ep x) (clique_nonneg hc k (nbr_nonneg hc hw x))
      · exact mul_le_mul_of_nonneg_right (eq' x) (clique_nonneg hc (k+1) (nbr_nonneg hc.flip hw x))
    _ = mass w^e * ((∑ x, w x * p x * u x) + ∑ x, w x * v x) := by
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ mass w^e * ((∑ x, w x * p x * u x) + ∑ x, w x * q x * u x) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (cross_le hc hc.flip k hw) _)
        (pow_nonneg (mass_nonneg hw) _)
    _ = _ := by
      rw [← Finset.sum_add_distrib, pow_succ, clique, Finset.mul_sum, Finset.mul_sum]
      unfold u
      refine Finset.sum_congr rfl fun x _ => ?_
      have h : p x + q x = mass w := mass_split w c x
      rw [show w x*p x*clique c k (nbr w c x) + w x*q x*clique c k (nbr w c x) =
        w x*(p x+q x)*clique c k (nbr w c x) by ring, h]
      ring

/-- Homogeneous joint density inequality of total degree seven. -/
def Bound (c : V → V → ℝ) (k l e f : ℕ) (a : ℝ) : Prop :=
  ∀ (w : V → ℝ), Nonneg w →
    a * mass w^7 ≤ mass w^e * clique c k w + mass w^f * clique (opposite c) l w

theorem rooted_step {c : V → V → ℝ} (hc : Colour c) {k l e f : ℕ} {a b d : ℝ}
    (red : Bound c k (l+1) (e+1) f a) (blue : Bound c (k+1) l e (f+1) b)
    (mix : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → d*(p+q)^7 ≤ a*p^7+b*q^7) :
    Bound c (k+1) (l+1) e f d := by
  intro w hw
  have hs := mass_nonneg hw
  rcases hs.eq_or_lt with hz | hp
  · rw [← hz]
    simp only [zero_pow (by decide : 7 ≠ 0), mul_zero]
    exact add_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (clique_nonneg hc _ hw))
      (mul_nonneg (pow_nonneg (by norm_num) _) (clique_nonneg hc.flip _ hw))
  apply (mul_le_mul_iff_right₀ hp).mp
  let r := fun x => nbr w c x
  let s := fun x => nbr w (opposite c) x
  have hloc (x : V) := (mix (mass (r x)) (mass (s x)) (mass_nonneg (nbr_nonneg hc hw x))
    (mass_nonneg (nbr_nonneg hc.flip hw x))).trans
      (add_le_add (red (r x) (nbr_nonneg hc hw x)) (blue (s x) (nbr_nonneg hc.flip hw x)))
  change mass w * _ ≤ mass w * _
  calc
    _ = ∑ x, w x * (d * (mass (r x) + mass (s x))^7) := by
      simp only [r, s, mass_split]
      exact Finset.sum_mul _ _ _
    _ ≤ ∑ x, w x * ((mass (r x)^(e+1)*clique c k (r x) + mass (r x)^f*clique (opposite c) (l+1) (r x)) +
          (mass (s x)^e*clique c (k+1) (s x) + mass (s x)^(f+1)*clique (opposite c) l (s x))) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hloc x) (hw x)
    _ = (∑ x, w x * (mass (r x)^(e+1)*clique c k (r x) + mass (s x)^e*clique c (k+1) (s x))) +
        ∑ x, w x * (mass (s x)^(f+1)*clique (opposite c) l (s x) + mass (r x)^f*clique (opposite c) (l+1) (r x)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ mass w^(e+1)*clique c (k+1) w + mass w^(f+1)*clique (opposite c) (l+1) w := by
      apply add_le_add (colour_budget hc k e hw)
      simpa only [opposite_twice] using colour_budget hc.flip l f hw
    _ = _ := by ring

end C89d
