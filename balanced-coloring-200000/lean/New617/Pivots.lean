module
public import New617.Algebra
@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA.Model.Frame
set_option maxHeartbeats 1600000
variable {V : Type*} [Fintype V] {M : Model V} {r : ℕ} {u : Setup} (F : M.Frame u r)

lemma outside (i) (hi : i ∈ F.L) : Disjoint (F.C i) F.Y :=
  (F.out i hi).mono_left (F.inc i hi)

lemma spare (T I : Finset V) (sub : I ⊆ F.L) (dis : ∀ i ∈ I, Disjoint (F.C i) T)
    (w : V → V → ℝ) (wn : F.valid w)
    (full : ∀ i ∈ I, ∀ y ∈ T, touch M.G i y → 1 ≤ ∑ x ∈ F.C i, w i x) :
    (T.card:ℝ)+I.card ≤ r + rect M.edges.cost T T/2 +
      (∑ y ∈ T, F.hit w y) + F.link w w/2 := by
  let q := fun i x => if x=i ∧ ∀ y ∈ T, ¬touch M.G i y then 1 else w i x
  have pos (i) (hi : i ∈ I) (x) (hx : x ∈ F.C i) : 0 ≤ q i x := by
    unfold q; split
    · exact zero_le_one
    exact wn i (sub hi) x hx
  have mass (i) (hi : i ∈ I) : 1 ≤ ∑ x ∈ F.C i, q i x := by
    by_cases a : ∀ y ∈ T, ¬touch M.G i y
    · have mem : i ∈ F.C i := mem_filter.mpr
        ⟨mem_univ _,support_pivot F.light.piv.ind (F.light.sub (sub hi))⟩
      exact (show 1 ≤ q i i by unfold q; rw [ite_eq_left ⟨rfl,a⟩]).trans (single_le_sum (pos i hi) mem)
    have bad := a
    push Not at bad
    obtain ⟨y,hy,hit⟩ := bad
    simpa [q,a] using full i hi y hy hit
  have cap := M.clash F.light.piv.cap T I F.C q (fun _ hi _ hj n =>
    F.csep (sub hi) (sub hj) n) dis pos mass
  refine cap.trans (add_le_add (add_le_add_right ?_ _) (div_le_div_of_nonneg_right ?_ (by norm_num)))
  · refine sum_le_sum fun y hy => ?_
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun i =>
      avg (F.C i) (w i) fun x => M.cl x y) sub (fun i hi _ =>
        sum_nonneg fun x hx => mul_nonneg (wn i hi x hx) (cl0 ..)))
    refine sum_le_sum fun i hi => sum_le_sum fun x hx => ?_
    unfold q; split
    · rename_i a
      simp [a.1,cl,a.2 y hy]
    exact le_rfl
  have apart {i j x} (hi : i ∈ I) (ne : i ≠ j) (hx : x ∈ F.C j) : M.cl i x = 0 := by
    apply ite_eq_right
    intro t
    have m : i ∈ support M.G F.P x := mem_filter.mpr ⟨F.light.sub (sub hi),t⟩
    rw [(mem_filter.mp hx).2] at m
    exact ne (mem_singleton.mp m)
  have nn (i) (hi : i ∈ F.L) (j) (hj : j ∈ F.L) : 0 ≤ offPair M.cl F.C w w i j := by
    unfold offPair;split
    · exact le_rfl
    exact sum_nonneg fun x hx => mul_nonneg (wn i hi x hx)
      (sum_nonneg fun y hy => mul_nonneg (wn j hj y hy) (cl0 ..))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun i =>
    ∑ j ∈ F.L, offPair M.cl F.C w w i j) sub fun i hi _ => sum_nonneg (nn i hi))
  refine sum_le_sum fun i hi => le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=offPair M.cl F.C w w i)
    sub fun j hj _ => nn i (sub hi) j hj)
  refine sum_le_sum fun j hj => ?_
  unfold offPair;split
  · exact le_rfl
  rename_i n
  simp only [pair,avg,mul_sum]
  refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
  unfold q
  split
  · rename_i a
    simp only [a.1,apart hi n hy,mul_zero,le_refl]
  split
  · rename_i a
    rw [a.1,M.clsym,apart hj (Ne.symm n) hx];simp
  exact le_rfl

variable {F} {s : Scale} {O : Finset V} {B : V → Finset V}
namespace Route
variable (p : F.Route s O B)
lemma ok (y) : F.valid (p.π y) := fun i _ x _ => p.pn y i x
lemma selfHit (y) : F.hit (p.π y) y = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun x _ => ?_
  by_cases a : p.π y i x = 0
  · simp [a]
  simp [cl,(p.src y i x a).2.2.1]
lemma selfLink (z) : F.link (p.π z) (p.π z) = 0 := by
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  unfold offPair;split
  · rfl
  rename_i n
  simp only [pair,avg,mul_sum]
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  by_cases a : p.π z i x = 0
  · simp [a]
  by_cases b : p.π z j y = 0
  · simp [b]
  exact (n (F.uniqueW hi hj (p.src z i x a).2.1 (p.src z j y b).2.1)).elim

def price : Model V where
  G := M.G
  ρ := M.ρ
  pos := M.pos
  small := M.small
  cost := fun y z => F.hit (p.π y) z + F.hit (p.π z) y + F.link (p.π y) (p.π z)
  sym := fun y z => by rw [add_comm (F.hit ..),F.swap]
  nn := fun y z => add_nonneg (add_nonneg (F.hit_pos (p.ok y) z)
    (F.hit_pos (p.ok z) y)) (F.link_pos (p.ok y) (p.ok z))
  diag := fun y => by rw [p.selfHit,p.selfLink];ring

def joint : Model V where
  G := M.G
  ρ := M.ρ
  pos := M.pos
  small := M.small
  cost := fun y z => M.edges.cost y z + p.price.cost y z
  sym := fun y z => by rw [M.edges.sym y z,p.price.sym y z]
  nn := fun y z => add_nonneg (M.edges.nn y z) (p.price.nn y z)
  diag := fun y => by rw [M.edges.diag,p.price.diag,add_zero]

def fee (R : Finset V) (q : V → V → ℝ) (y : V) :=
  F.hit q y + F.link (p.π y) q + ∑ x ∈ R, F.hit (p.π y) x
lemma fee_nn (R : Finset V) {q : V → V → ℝ} (hq : F.valid q) (y : V) :
    0 ≤ p.fee R q y := add_nonneg (add_nonneg (F.hit_pos hq _)
    (F.link_pos (p.ok _) hq)) (sum_nonneg fun _ _ => F.hit_pos (p.ok _) _)

lemma price_eq (Z : Finset V) (a : V → ℝ) :
    rect (fun x y => a x * (a y * p.price.cost x y)) Z Z =
      2*(∑ y ∈ Z, a y*F.hit (F.mix Z a p.π) y) +
      F.link (F.mix Z a p.π) (F.mix Z a p.π) := by
  change (∑ x ∈ Z, ∑ y ∈ Z, a x * (a y * (F.hit (p.π x) y + F.hit (p.π y) x +
    F.link (p.π x) (p.π y)))) = _
  rw [F.link_mix]
  simp only [F.hit_mix,F.link_mix',mul_add,mul_sum,sum_add_distrib]
  have sw : (∑ x ∈ Z, ∑ y ∈ Z, a x * (a y * F.hit (p.π x) y)) =
      ∑ x ∈ Z, ∑ y ∈ Z, a x * (a y * F.hit (p.π y) x) := by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm ..
  rw [sw]; simp only [← sum_add_distrib]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end Route
end CaseA.Model.Frame
