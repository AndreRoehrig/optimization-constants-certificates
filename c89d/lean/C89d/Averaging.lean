import C89d.Cover
import C89d.Catalogue
import Mathlib.GroupTheory.Perm.Fin

namespace C89d.Flag
open scoped BigOperators
open Cover
noncomputable section

def restrict {n t : ℕ} (G : Graph n) (e : Fin t → Fin n) : Graph t :=
  fun i j => G (e i) (e j)

def host {V : Type*} {n : ℕ} (c : V → V → Bool) (v : Fin n → V) : Graph n :=
  fun i j => if i = j then false else c (v i) (v j)

theorem host_simple {V : Type*} {n : ℕ} {c : V → V → Bool}
    (hs : ∀ i j, c i j = c j i) (v : Fin n → V) : Simple (host c v) := by
  constructor
  · intro i; simp [host]
  · intro i j; by_cases h : i = j
    · subst j; rfl
    · simp [host, h, Ne.symm h, hs (v i) (v j)]

theorem host_restrict {V : Type*} {n t : ℕ} (c : V → V → Bool) (v : Fin n → V)
    (e : Fin t → Fin n) (he : Function.Injective e) :
    restrict (host c v) e = host c (v ∘ e) := by
  funext i j
  simp [restrict, host, he.eq_iff]

def symm {n : ℕ} (f : Graph n → ℤ) (G : Graph n) : ℤ :=
  ∑ p : Equiv.Perm (Fin n), f (restrict G p)

theorem symm_iso {n : ℕ} (f : Graph n → ℤ) {G H : Graph n} (h : Iso G H) :
    symm f G = symm f H := by
  classical
  obtain ⟨q,hq⟩ := h
  let e : Equiv.Perm (Equiv.Perm (Fin n)) :=
    ⟨fun p => p.trans q, fun p => p.trans q.symm, fun p => by ext; simp,
      fun p => by ext; simp⟩
  unfold symm
  calc
    _ = ∑ p, f (restrict H (e p)) := by
      refine Finset.sum_congr rfl fun p _ => congrArg f ?_
      funext i j; exact hq (p i) (p j)
    _ = _ := Equiv.sum_comp e (fun p : Equiv.Perm (Fin n) => f (restrict H p))

variable {V : Type*} [Fintype V]

theorem sample_sum {n : ℕ} {ι : Type*} [Fintype ι] (w : V → ℝ)
    (f : ι → (Fin n → V) → ℝ) :
    sample w (fun v => ∑ i, f i v) = ∑ i, sample w (f i) := by
  classical simp only [sample, Finset.mul_sum]; exact Finset.sum_comm

/-- An ordered inequality may be checked after averaging over labels on just
the representatives. The conclusion is the original ordered expectation. -/
theorem expectation_of_host_slacks {c : V → V → Bool} (hs : ∀ i j, c i j = c j i)
    {w : V → ℝ} (hw : Nonneg w) (f : Graph 8 → ℤ)
    (checked : ∀ i, 0 ≤ symm f (row 8 12345 i)) :
    0 ≤ sample w (fun v => (f (host c v) : ℝ)) := by
  classical
  have hu (v : Fin 8 → V) : 0 ≤ symm f (host c v) := by
    obtain ⟨i,hi⟩ := all_eight (host c v) (host_simple hs v)
    rw [symm_iso f hi]; exact checked i
  have h : 0 ≤ sample w (fun v => (symm f (host c v) : ℝ)) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (weight_nonneg hw v) (by change 0 ≤ (symm f (host c v) : ℝ); exact_mod_cast hu v)
  have hp (p : Equiv.Perm (Fin 8)) : sample w (fun v =>
      (f (restrict (host c v) p) : ℝ)) = sample w (fun v => (f (host c v) : ℝ)) := by
    simp_rw [host_restrict c _ p p.injective]
    exact sample_permute w p (fun v => (f (host c v) : ℝ))
  simp only [symm, Int.cast_sum, sample_sum, hp, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h (by exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin 8)))

def firstTail (r m : ℕ) : Fin (r+m) → Fin (r+(m+m)) :=
  Fin.addCases (Fin.castAdd (m+m)) (fun i => Fin.natAdd r (Fin.castAdd m i))
def secondTail (r m : ℕ) : Fin (r+m) → Fin (r+(m+m)) :=
  Fin.addCases (Fin.castAdd (m+m)) (fun i => Fin.natAdd r (Fin.natAdd m i))

omit [Fintype V] in
theorem first_append {r m : ℕ} (x : Fin r → V) (y z : Fin m → V) :
    (Fin.append x (Fin.append y z)) ∘ firstTail r m = Fin.append x y := by
  funext i
  induction i using Fin.addCases <;> simp [firstTail]
omit [Fintype V] in
theorem second_append {r m : ℕ} (x : Fin r → V) (y z : Fin m → V) :
    (Fin.append x (Fin.append y z)) ∘ secondTail r m = Fin.append x z := by
  funext i
  induction i using Fin.addCases <;> simp [secondTail, -Fin.natAdd_eq_addNat]

theorem first_injective (r m : ℕ) : Function.Injective (firstTail r m) := by
  intro i j h
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp_all [firstTail, Fin.ext_iff]
theorem second_injective (r m : ℕ) : Function.Injective (secondTail r m) := by
  intro i j h
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp_all [secondTail, Fin.ext_iff] <;> omega

/-- Arbitrary rooted flag features give valid integral squares, including on
samples that repeat vertices of the underlying graph. -/
theorem square_mean {r m : ℕ} (c : V → V → Bool) {w : V → ℝ} (hw : Nonneg w)
    (f : Graph (r+m) → ℤ) :
    0 ≤ sample w (fun v : Fin (r+(m+m)) → V =>
      (f (restrict (host c v) (firstTail r m)) *
       f (restrict (host c v) (secondTail r m)) : ℤ)) := by
  simp_rw [host_restrict c _ _ (first_injective r m), host_restrict c _ _ (second_injective r m)]
  rw [sample_split (r := r) (s := m+m)]
  simp_rw [sample_split (r := m) (s := m), first_append, second_append, Int.cast_mul]
  exact conditional_square hw (fun x y => (f (host c (Fin.append x y)) : ℝ))

/-- A Gram block may have any finite rank and any integer flag features. -/
theorem gram_mean {r m : ℕ} {ι : Type*} [Fintype ι] (c : V → V → Bool)
    {w : V → ℝ} (hw : Nonneg w) (f : ι → Graph (r+m) → ℤ) :
    0 ≤ sample w (fun v : Fin (r+(m+m)) → V =>
      ((∑ i, f i (restrict (host c v) (firstTail r m)) *
         f i (restrict (host c v) (secondTail r m)) : ℤ) : ℝ)) := by
  simp only [Int.cast_sum, sample_sum]
  exact Finset.sum_nonneg fun i _ => square_mean c hw (f i)

end
end C89d.Flag
