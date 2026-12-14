module
public import New617.Route
@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA.Model.Frame
set_option maxHeartbeats 1600000
variable {V : Type*} [Fintype V] {M : Model V} {r : ℕ} {u : Setup} (F : M.Frame u r)

abbrev hit := hits M.cl F.L F.C
abbrev link := links M.cl F.L F.C
def uniform (_ : M.Frame u r) (v : V → ℝ) := fun i (_ : V) => v i
def mix (_ : M.Frame u r) (T : Finset V) (a : V → ℝ) (w : V → V → V → ℝ) :=
  fun i x => ∑ y ∈ T, a y * w y i x
def valid (v : V → V → ℝ) := ∀ i ∈ F.L, ∀ x ∈ F.C i, 0 ≤ v i x
def smaller (v w : V → V → ℝ) := ∀ i ∈ F.L, ∀ x ∈ F.C i, v i x ≤ w i x
variable {v w v' w' : V → V → ℝ}
omit [Fintype V] in
lemma cl0 (x y : V) : 0 ≤ M.cl x y := by unfold cl; split <;> norm_num
lemma hit_pos (a : F.valid v) (y : V) : 0 ≤ F.hit v y :=
  sum_nonneg fun i hi => sum_nonneg fun x hx => mul_nonneg (a i hi x hx) (cl0 ..)
lemma link_pos (a : F.valid v) (b : F.valid w) : 0 ≤ F.link v w := by
  apply sum_nonneg; intro i hi; apply sum_nonneg; intro j hj
  unfold offPair; split
  · exact le_rfl
  exact sum_nonneg fun x hx => mul_nonneg (a i hi x hx) (sum_nonneg fun y hy =>
    mul_nonneg (b j hj y hy) (cl0 ..))
lemma hit_le (a : F.smaller v v') (y : V) : F.hit v y ≤ F.hit v' y :=
  sum_le_sum fun i hi => sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_right (a i hi x hx) (cl0 ..)
lemma link_le (a : F.valid v) (b : F.valid w) (c : F.smaller v v') (d : F.smaller w w') :
    F.link v w ≤ F.link v' w' := by
  apply sum_le_sum; intro i hi; apply sum_le_sum; intro j hj
  unfold offPair; split
  · exact le_rfl
  exact sum_le_sum fun x hx => mul_le_mul (c i hi x hx)
    (sum_le_sum fun y hy => mul_le_mul_of_nonneg_right (d j hj y hy) (cl0 ..))
    (sum_nonneg fun y hy => mul_nonneg (b j hj y hy) (cl0 ..))
    ((a i hi x hx).trans (c i hi x hx))

variable (v w v' : V → V → ℝ)
lemma swap : F.link v w = F.link w v := by
  unfold link links rect
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold offPair; rw [eq_comm (a:=j) (b:=i)]
  split
  · rfl
  exact pair_sym M.clsym ..
lemma hit_add (y : V) : F.hit (fun i x => v i x + w i x) y = F.hit v y + F.hit w y := by
  simp [hit,hits,avg,add_mul,sum_add_distrib]
lemma link_add : F.link (fun i x => v i x + w i x) v' = F.link v v' + F.link w v' := by
  unfold link links rect
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold offPair;split <;> simp [pair,avg,add_mul,sum_add_distrib]
lemma link_add' : F.link v' (fun i x => v i x + w i x) = F.link v' v + F.link v' w := by
  rw [F.swap,F.link_add,F.swap v,F.swap w]
lemma hit_mul (c : ℝ) (y : V) : F.hit (fun i x => c * v i x) y = c*F.hit v y := by
  simp [hit,hits,avg,mul_assoc,mul_sum]
lemma link_mul (c : ℝ) : F.link (fun i x => c * v i x) w = c*F.link v w := by
  unfold link links rect
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold offPair;split <;> simp [pair,avg,mul_assoc,mul_sum]
lemma hit_mix (T : Finset V) (a : V → ℝ) (p : V → V → V → ℝ) (y : V) :
    F.hit (F.mix T a p) y = ∑ z ∈ T, a z * F.hit (p z) y := by
  induction T using Finset.induction_on with
  | empty => simp [mix,hit,hits,avg]
  | @insert i T h ih =>
    unfold mix at ih ⊢
    simp only [sum_insert h]
    rw [F.hit_add,F.hit_mul,ih]
lemma link_mix (T : Finset V) (a : V → ℝ) (p : V → V → V → ℝ) :
    F.link (F.mix T a p) w = ∑ z ∈ T, a z * F.link (p z) w := by
  induction T using Finset.induction_on with
  | empty => simp [mix,link,links,offPair,rect,pair,avg]
  | @insert i T h ih =>
    unfold mix at ih ⊢
    simp only [sum_insert h]
    rw [F.link_add,F.link_mul,ih]
lemma link_mix' (T : Finset V) (a : V → ℝ) (p : V → V → V → ℝ) :
    F.link w (F.mix T a p) = ∑ z ∈ T, a z * F.link w (p z) := by
  rw [F.swap,F.link_mix]
  exact sum_congr rfl fun z _ => by rw [F.swap]
lemma hit_const (q : V → ℝ) :
    M.ρ^2*(∑ y ∈ F.Y, F.hit (F.uniform q) y) = ∑ i ∈ F.L, q i*M.cross (F.C i) F.Y := by
  unfold hit hits uniform avg cross rect
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s:=F.Y),mul_left_comm]
  simp only [mul_sum]
lemma link_const (q t : V → ℝ) :
    M.ρ^2*F.link (F.uniform q) (F.uniform t) =
      rect (fun i j => q i*t j*M.offCross F.C i j) F.L F.L := by
  unfold link links rect
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold offPair offCross;split
  · simp
  unfold pair avg uniform cross rect
  simp only [mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
lemma energy (q : V → ℝ) :
    M.interaction F.Y F.C F.L q =
    M.ρ^2*(2*(∑ y ∈ F.Y, F.hit (F.uniform q) y)+ F.link (F.uniform q) (F.uniform q)) := by
  unfold interaction
  rw [← F.hit_const,← F.link_const]
  ring
end CaseA.Model.Frame
