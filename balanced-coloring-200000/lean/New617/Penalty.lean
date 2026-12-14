module
public import New617.Pivots
@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA.Model.Frame
set_option maxHeartbeats 1600000
variable {V : Type*} [Fintype V] {M : Model V} {r : ℕ} {u : Setup} (F : M.Frame u r)

variable {F} {s : Scale} {O : Finset V} {B : V → Finset V}
namespace Route
variable (p : F.Route s O B)
lemma conditional (I R Z : Finset V) (sub : I ⊆ F.L)
    (dis : ∀ i ∈ I, Disjoint (F.C i) R) (ind : M.G.IsIndepSet (R:Set V))
    (hz : Z ⊆ F.Y) (pos : ∀ y ∈ Z, 0 < p.t y)
    (avoid : ∀ x ∈ R, ∀ y ∈ Z, ¬touch M.G x y)
    (q : V → V → ℝ) (qn : F.valid q)
    (full : ∀ i ∈ I, (i ∈ O ∧ ∀ x ∈ R, ¬touch M.G i x) ∨ (1 ≤ ∑ z ∈ F.C i, q i z))
    (safe : ∀ i ∈ F.L, ∀ x ∈ F.C i, ∀ y ∈ R, touch M.G x y → q i x = 0) :
    (R.card:ℝ)+Z.card+I.card ≤ r + p.joint.bill (p.fee R q) Z + F.link q q/2 := by
  let w := F.mix Z (fun _ => 1) p.π
  have wn (i x) : 0 ≤ w i x := sum_nonneg fun y _ => mul_nonneg zero_le_one (p.pn y i x)
  have rz : Disjoint R Z := disjoint_left.mpr fun x hx hy => avoid x hx x hy (Or.inl rfl)
  have cap := F.spare (R ∪ Z) I sub (fun i hi =>
    disjoint_union_right.mpr ⟨dis i hi,(F.outside i (sub hi)).mono_right hz⟩)
    (fun i x => q i x + w i x) (fun i hi x hx => add_nonneg (qn i hi x hx) (wn i x))
    (by
      intro i hi y hy t
      rw [sum_add_distrib]
      rcases full i hi with ⟨a,b⟩|a
      · have yz := (mem_union.mp hy).resolve_left (fun yr => b _ yr t)
        refine le_add_of_nonneg_of_le (sum_nonneg (qn i (sub hi)))
          ((p.full y (hz yz) (pos y yz) i a t).trans (sum_le_sum fun x _ => ?_))
        simpa only [one_mul,w,mix] using single_le_sum
          (f:=fun z => 1 * p.π z i x) (fun z _ => mul_nonneg zero_le_one (p.pn z i x)) yz
      exact le_add_of_le_of_nonneg a (sum_nonneg fun _ _ => wn ..))
  have edges : rect M.edges.cost (R ∪ Z) (R ∪ Z) = rect M.edges.cost Z Z := by
    have x : rect M.edges.cost R Z = 0 := by
      exact sum_eq_zero fun x hx => sum_eq_zero fun y hy =>
        ite_eq_right fun h => avoid x hx y hy (Or.inr h)
    have y : rect M.edges.cost Z R = 0 := by
      exact sum_eq_zero fun y hy => sum_eq_zero fun x hx =>
        ite_eq_right fun h => avoid x hx y hy (Or.inr h.symm)
    have z := M.edge_zero ind
    unfold rect at *
    simp only [sum_union rz,sum_add_distrib,x,y,z,zero_add]
  have free : (∑ x ∈ R, F.hit q x) = 0 := by
    refine sum_eq_zero fun x hx => sum_eq_zero fun i hi => sum_eq_zero fun y hy => ?_
    by_cases a : touch M.G y x
    · simp [safe i hi y hy x hx a]
    simp [cl,a]
  have ht : (∑ x ∈ R, F.hit w x) = ∑ y ∈ Z, ∑ x ∈ R, F.hit (p.π y) x := by
    simp only [w,F.hit_mix,one_mul];rw [sum_comm]
  have lk : F.link w q = ∑ y ∈ Z, F.link (p.π y) q := by
    simp only [w,F.link_mix,one_mul]
  have h : rect p.price.cost Z Z = 2*(∑ y ∈ Z, F.hit w y) + F.link w w := by
    simpa only [one_mul] using p.price_eq Z (fun _ => 1)
  have bill : p.joint.bill (p.fee R q) Z =
      ((∑ y ∈ Z, F.hit q y)+ F.link w q + ∑ x ∈ R, F.hit w x) +
      (rect M.edges.cost Z Z + rect p.price.cost Z Z)/2 := by
    rw [ht,lk]
    simp only [Model.bill,fee,joint,rect,sum_add_distrib]
  rw [card_union_of_disjoint rz,Nat.cast_add,edges,sum_union rz,F.link_add,F.link_add',
    F.link_add',F.swap q w] at cap
  simp only [F.hit_add,sum_add_distrib,free] at cap
  rw [bill,h]
  linarith only [cap]

lemma packed (eq : s.D = 0) (all : O = F.L) :
    ∀ I ⊆ F.Y, M.G.IsIndepSet (I:Set V) → (I.card:ℝ) - rect p.price.cost I I/2 ≤ F.k := by
  intro I hi ind
  have ht (y) (hy : y ∈ I) : 0 < p.t y := by
    have b := mul_le_mul_of_nonneg_left (single_le_sum (f:=fun x => 1 - p.t x)
      (fun x _ => sub_nonneg.mpr (p.th x)) (hi hy)) M.pos.le
    have up := b.trans (p.loss.trans_eq eq)
    have := nonpos_of_mul_nonpos_right up M.pos
    linarith
  have h := p.conditional F.L ∅ I Subset.rfl (by simp)
    (by intro x hx; simp at hx) hi ht (by simp) (fun _ _ => 0)
    (fun _ _ _ _ => le_rfl) (by intro i a;exact Or.inl ⟨all ▸ a,by simp⟩) (by simp)
  have h0 : F.link (fun _ _ => 0) (fun _ _ => 0) = 0 := by
    simp [link,links,rect,offPair,pair,avg]
  have z (y : V) : p.fee ∅ (fun _ _ => 0) y = 0 := by
    rw [fee,F.swap]
    simp [hit,hits,link,links,rect,offPair,pair,avg]
  have b : rect p.joint.cost I I = rect M.edges.cost I I + rect p.price.cost I I := by
    simp [joint,rect,sum_add_distrib]
  rw [h0,Model.bill,b,M.edge_zero ind] at h
  simp only [z,sum_const_zero,card_empty,Nat.cast_zero,zero_div] at h
  have c : (F.L.card:ℝ)+F.k = r := by exact_mod_cast F.count
  linarith only [h,c]
end Route
end CaseA.Model.Frame
