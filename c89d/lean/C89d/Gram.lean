import C89d.Averaging
import C89dDirect
import C89d.WalkData

namespace C89d.Direct
open scoped BigOperators

/-- The dimension and dot products are checked on the actual integer rows
of every nonempty block. Zero is a distinguished flag with zero vector. -/
def Valid (b : Index) : Prop :=
  (∀ i : Fin b.flags.size, b.flags[i.val]! ≤ b.width) ∧
  (∀ i j : Fin b.width, b.gram[i.val*b.width+j.val]! =
    ∑ r : Fin b.rank, (b.factors[i.val]!)[r.val]! * (b.factors[j.val]!)[r.val]!)

instance (b : Index) : Decidable (Valid b) := by unfold Valid; infer_instance

def ValidData (d : Data) : Prop := ∀ k : Fin 4,
  (d[k.val]!).size = 2^(Hosts.tri (2*k.val)) ∧
  ∀ j : Fin (d[k.val]!).size, Valid (d[k.val]!)[j.val]!

instance (d : Data) : Decidable (ValidData d) := by unfold ValidData; infer_instance

def coordinate (b : Index) (a : ℕ) (r : Fin b.rank) : ℤ :=
  if b.width == 0 || b.flags[a]! == 0 then 0 else (b.factors[b.flags[a]!-1]!)[r.val]!

theorem lookup_gram {b : Index} (h : Valid b) (i j : ℕ) :
    lookup b i j = ∑ r : Fin b.rank, coordinate b i r * coordinate b j r := by
  by_cases hz : b.width = 0
  · simp [lookup,coordinate,hz]
  have hf (a : ℕ) : b.flags[a]! ≤ b.width := by
    by_cases ha : a < b.flags.size
    · exact h.1 ⟨a,ha⟩
    · rw [getElem!_neg b.flags a ha]; exact Nat.zero_le _
  by_cases hi : b.flags[i]! = 0
  · simp [lookup,coordinate,hz,hi]
  by_cases hj : b.flags[j]! = 0
  · simp [lookup,coordinate,hz,hj]
  have x : b.flags[i]!-1 < b.width := by have := hf i; omega
  have y : b.flags[j]!-1 < b.width := by have := hf j; omega
  simpa [lookup,coordinate,hz,hi,hj] using h.2 ⟨_,x⟩ ⟨_,y⟩

def feature (family : Family) (bits : ℕ) (b : Fin family.size)
    (r : Fin (family[b.val]!).rank) (word : ℕ) : ℤ :=
  if word % 2^bits = b.val then coordinate family[b.val]! (word >>> bits) r else 0

theorem term_gram {family : Family} {bits : ℕ} (hs : family.size = 2^bits)
    (hv : ∀ b : Fin family.size, Valid family[b.val]!) {left right : ℕ}
    (same : left % 2^bits = right % 2^bits) :
    term family bits left right =
      ∑ b : Fin family.size, ∑ r : Fin (family[b.val]!).rank,
        feature family bits b r left * feature family bits b r right := by
  let b : Fin family.size := ⟨left % 2^bits, by rw [hs]; exact Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  rw [Finset.sum_eq_single b]
  · simpa [term,feature,b,← same] using lookup_gram (hv b) (left >>> bits) (right >>> bits)
  · intro j _ hj
    have hneq : left % 2^bits ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [feature,hneq]
  · simp

end C89d.Direct
