import C89d.Averaging
import C89d.WalkData
import Mathlib.Tactic.FinCases

namespace C89d.Flag
open Cover Direct

def readWord (w : Word) : Graph 8 := fun i j =>
  if i.val = j.val then false else w.getLsbD (Hosts.tri (max i.val j.val) + min i.val j.val)

def pairList (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun j => ((List.finRange n).filter (· < j)).map fun i => (i,j)

def packBits : List Bool → Word
  | [] => 0
  | b::bs => (packBits bs <<< 1) ||| (if b then 1 else 0)

def pack {n : ℕ} (G : Graph n) : Word :=
  packBits ((pairList n).map fun ij => G ij.1 ij.2)

theorem bit_of_packBits (b : List Bool) {k : Nat} (hk : k < 28) :
    (packBits b).getLsbD k = b[k]?.getD false := by
  induction b generalizing k with
  | nil => simp [packBits]
  | cons a b ih =>
    cases k with
    | zero => cases a <;> simp [packBits]
    | succ k =>
      have hk' : k < 28 := by omega
      cases a <;> simp [packBits, hk] <;> exact ih hk'

theorem pair_position : ∀ (i j : Fin 8), i < j →
    (pairList 8)[Hosts.tri j.val+i.val]? = some (i,j) ∧ Hosts.tri j.val+i.val < 28 := by
  native_decide

theorem read_pack {G : Graph 8} (hG : Simple G) : readWord (pack G) = G := by
  funext i j
  rcases lt_trichotomy i j with h|h|h
  · have hh := pair_position i j h
    have h' : i.val < j.val := h
    simp [readWord, ne_of_lt h', max_eq_right h'.le, min_eq_left h'.le, pack,
      bit_of_packBits _ hh.2, hh.1]
  · subst j; simp [readWord,hG.1]
  · have hh := pair_position j i h
    have h' : j.val < i.val := h
    simp [readWord, ne_of_gt h', max_eq_left h'.le, min_eq_right h'.le, pack,
      bit_of_packBits _ hh.2, hh.1, hG.2 j i]

theorem pack_read (w : Word) : pack (readWord w) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have existsEdge : ∀ i : Fin 28, ∃ a b : Fin 8, a < b ∧ Hosts.tri b.val+a.val = i.val := by
    native_decide
  obtain ⟨a,b,hab,hidx⟩ := existsEdge ⟨i,hi⟩
  have hh := pair_position a b hab
  change Hosts.tri b.val+a.val = i at hidx
  rw [← hidx]
  have hab' : a.val < b.val := hab
  simp [pack, bit_of_packBits _ hh.2, hh.1, readWord, ne_of_lt hab',
    max_eq_right hab'.le, min_eq_left hab'.le]

def flip (G : Graph 8) : Graph 8 := fun i j => if i = j then false else !(G i j)

theorem flip_read (w : Word) : flip (readWord w) = readWord (~~~w) := by
  funext i j
  by_cases h : i = j
  · subst j; simp [flip,readWord]
  · have hb : ∀ (a b : Fin 8), a ≠ b → Hosts.tri (max a.val b.val)+min a.val b.val < 28 := by native_decide
    simp [flip,readWord,h, Fin.val_ne_of_ne h, hb i j h]

def adjacent (i : Nat) : Equiv.Perm (Fin 8) :=
  if hi : i < 7 then Equiv.swap ⟨i,by omega⟩ ⟨i+1,by omega⟩ else Equiv.refl _

def rebuild (w : Word) : Nat → Word
  | 0 => 0
  | n+1 => rebuild w n ^^^ (if w.getLsbD n then (1 : Word) <<< n else 0)

theorem rebuild_all (w : Word) : rebuild w 28 = w := by
  simp only [rebuild]; bv_decide

theorem read_xor (x y : Word) (a b : Fin 8) : readWord (x ^^^ y) a b =
    (readWord x a b ^^ readWord y a b) := by
  by_cases h : a.val = b.val <;> simp [readWord,h]

theorem exchange_linear (x y mask : Word) (d : Nat) :
    Direct.exchange (x ^^^ y) mask d = Direct.exchange x mask d ^^^ Direct.exchange y mask d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Direct.exchange, BitVec.getLsbD_xor, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  bv_decide

theorem swap_xor (x y : Word) (i : Fin 7) : Direct.swap (x ^^^ y) i.val =
    Direct.swap x i.val ^^^ Direct.swap y i.val := by
  fin_cases i <;> simp [Direct.swap,exchange_linear]

/-- The seven vertex transpositions are linear in the 28 adjacency bits. Each
is checked on the zero graph and every single-edge graph. -/
theorem read_swap_small (w : Word) (i : Fin 7) :
    readWord (Direct.swap w i.val) = restrict (readWord w) (adjacent i.val) := by
  have hz : ∀ (t : Fin 7) (a b : Fin 8), readWord (Direct.swap 0 t.val) a b =
      readWord 0 (adjacent t.val a) (adjacent t.val b) := by native_decide
  have basis : ∀ (t : Fin 7) (k : Fin 28) (a b : Fin 8),
      readWord (Direct.swap ((1 : Word) <<< k.val) t.val) a b =
        readWord ((1 : Word) <<< k.val) (adjacent t.val a) (adjacent t.val b) := by native_decide
  have go (k : Nat) (hk : k ≤ 28) (a b : Fin 8) :
      readWord (Direct.swap (rebuild w k) i.val) a b =
      readWord (rebuild w k) (adjacent i.val a) (adjacent i.val b) := by
    induction k with
    | zero => exact hz i a b
    | succ k ih =>
      simp only [rebuild,swap_xor,read_xor,ih (by omega)]
      split <;> first | rw [basis i ⟨k,by omega⟩ a b] | rw [hz i a b]
  funext a b; simpa [rebuild_all] using go 28 (by decide) a b

theorem read_swap (w : Word) (i : Nat) :
    readWord (Direct.swap w i) = restrict (readWord w) (adjacent i) := by
  by_cases h : i < 7
  · exact read_swap_small w ⟨i,h⟩
  · obtain ⟨j,rfl⟩ : ∃ j, i = j+7 := ⟨i-7,by omega⟩
    funext a b; simp [adjacent,h,Direct.swap,restrict]

set_option maxHeartbeats 0 in
theorem representative_word : ∀ (i : Fin 12346) (a b : Fin 8),
    row 8 12345 i a b = readWord (BitVec.ofNat 28 (representatives 8)[i.val]!) a b := by
  native_decide

end C89d.Flag
