import C89d.Words
import C89d.Gram

namespace C89d.Flag
open Direct Cover
open scoped BigOperators

def leftWord : Nat → Word → Word
  | 0, w => w &&& 63
  | 1, w => w &&& 1023
  | 2, w => w &&& 32767
  | _, w => w &&& 2097151

def rightWord : Nat → Word → Word
  | 0, w => ((w >>> (14#28)) &&& 1) ||| ((w >>> (18#28)) &&& 6) ||| ((w >>> (22#28)) &&& 56)
  | 1, w => (w &&& 1) ||| ((w >>> (9#28)) &&& 6) ||| ((w >>> (12#28)) &&& 24) ||| ((w >>> (15#28)) &&& 224) ||| ((w >>> (18#28)) &&& 768)
  | 2, w => (w &&& 63) ||| ((w >>> (9#28)) &&& 960) ||| ((w >>> (11#28)) &&& 15360) ||| ((w >>> (13#28)) &&& 16384)
  | _, w => (w &&& 32767) ||| ((w >>> (6#28)) &&& 2064384)

/-- Packing a restricted adjacency matrix is linear on its edge indicators. -/
theorem pack_xor {n : Nat} (G H : Graph n) :
    pack (fun i j => G i j ^^ H i j) = pack G ^^^ pack H := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pack, BitVec.getLsbD_xor,bit_of_packBits _ hi,List.getElem?_map]
  cases (pairList n)[i]? <;> rfl

def proj {r m : Nat} (e : Fin (r+m) → Fin 8) (w : Word) : Word :=
  pack (restrict (readWord w) e)

theorem proj_xor {r m : Nat} (e : Fin (r+m) → Fin 8) (x y : Word) :
    proj (r:=r) (m:=m) e (x ^^^ y) = proj (r:=r) (m:=m) e x ^^^ proj (r:=r) (m:=m) e y := by
  apply Eq.trans _ (pack_xor (restrict (readWord x) e) (restrict (readWord y) e))
  unfold proj; apply congrArg pack; funext i j; exact read_xor x y _ _

theorem linear_ext (f g : Word → Word)
    (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y) (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y)
    (zero : f 0 = g 0) (unit : ∀ i : Fin 28, f ((1 : Word) <<< i.val) = g ((1 : Word) <<< i.val))
    (w : Word) : f w = g w := by
  have go (k : Nat) (hk : k ≤ 28) : f (rebuild w k) = g (rebuild w k) := by
    induction k with
    | zero => exact zero
    | succ k ih =>
      simp only [rebuild,hf,hg,ih (by omega)]
      split <;> first | rw [unit ⟨k,by omega⟩] | rw [zero]
  simpa [rebuild_all] using go 28 (by decide)

theorem left_linear (t : Fin 4) (x y : Word) :
    leftWord t.val (x ^^^ y) = leftWord t.val x ^^^ leftWord t.val y := by
  fin_cases t <;> simp [leftWord] <;> bv_decide

theorem right_linear (t : Fin 4) (x y : Word) :
    rightWord t.val (x ^^^ y) = rightWord t.val x ^^^ rightWord t.val y := by
  fin_cases t <;> simp only [rightWord] <;> bv_decide

theorem left0_geometry (w : Word) :
    leftWord 0 w = pack (restrict (readWord w) (firstTail 0 4)) := by
  apply linear_ext (leftWord 0) (proj (r:=0) (m:=4) (firstTail 0 4))
  · exact left_linear (0 : Fin 4)
  · exact proj_xor _
  · native_decide
  · native_decide

theorem right0_geometry (w : Word) :
    rightWord 0 w = pack (restrict (readWord w) (secondTail 0 4)) := by
  apply linear_ext (rightWord 0) (proj (r:=0) (m:=4) (secondTail 0 4))
  · exact right_linear (0 : Fin 4)
  · exact proj_xor _
  · native_decide
  · native_decide

theorem left2_geometry (w : Word) :
    leftWord 1 w = pack (restrict (readWord w) (firstTail 2 3)) := by
  apply linear_ext (leftWord 1) (proj (r:=2) (m:=3) (firstTail 2 3))
  · exact left_linear (1 : Fin 4)
  · exact proj_xor _
  · native_decide
  · native_decide

theorem right2_geometry (w : Word) :
    rightWord 1 w = pack (restrict (readWord w) (secondTail 2 3)) := by
  apply linear_ext (rightWord 1) (proj (r:=2) (m:=3) (secondTail 2 3))
  · exact right_linear (1 : Fin 4)
  · exact proj_xor _
  · native_decide
  · native_decide

theorem left4_geometry (w : Word) :
    leftWord 2 w = pack (restrict (readWord w) (firstTail 4 2)) := by
  apply linear_ext (leftWord 2) (proj (r:=4) (m:=2) (firstTail 4 2))
  · exact left_linear (2 : Fin 4)
  · exact proj_xor _
  · native_decide
  · native_decide

theorem right4_geometry (w : Word) :
    rightWord 2 w = pack (restrict (readWord w) (secondTail 4 2)) := by
  apply linear_ext (rightWord 2) (proj (r:=4) (m:=2) (secondTail 4 2))
  · exact right_linear (2 : Fin 4)
  · exact proj_xor _
  · native_decide
  · native_decide

theorem left6_geometry (w : Word) :
    leftWord 3 w = pack (restrict (readWord w) (firstTail 6 1)) := by
  apply linear_ext (leftWord 3) (proj (r:=6) (m:=1) (firstTail 6 1))
  · exact left_linear (3 : Fin 4)
  · exact proj_xor _
  · native_decide
  · native_decide

theorem right6_geometry (w : Word) :
    rightWord 3 w = pack (restrict (readWord w) (secondTail 6 1)) := by
  apply linear_ext (rightWord 3) (proj (r:=6) (m:=1) (secondTail 6 1))
  · exact right_linear (3 : Fin 4)
  · exact proj_xor _
  · native_decide
  · native_decide

theorem right0_value (w : Word) : (rightWord 0 w).toNat = Direct.right0 w.toNat := by
  simp [rightWord,Direct.right0,BitVec.ushiftRight_eq']

theorem right2_value (w : Word) : (rightWord 1 w).toNat = Direct.right2 w.toNat := by
  simp [rightWord,Direct.right2,BitVec.ushiftRight_eq']

theorem right4_value (w : Word) : (rightWord 2 w).toNat = Direct.right4 w.toNat := by
  simp [rightWord,Direct.right4,BitVec.ushiftRight_eq']

theorem right6_value (w : Word) : (rightWord 3 w).toNat = Direct.right6 w.toNat := by
  simp [rightWord,Direct.right6,BitVec.ushiftRight_eq']

end C89d.Flag
