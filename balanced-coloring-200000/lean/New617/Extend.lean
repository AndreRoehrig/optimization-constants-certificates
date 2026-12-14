module
public import New617.Sampling
@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA.Model.Frame.State
set_option maxHeartbeats 1600000
variable {V : Type*} [Fintype V] {M : Model V} {r : ℕ} {u : Setup} {F : M.Frame u r} (s : F.State)

structure Need (I R : Finset V) (K : Finset (Finset V)) (j : ℕ) (z D E f loss : ℝ) : Prop where
  il : I ⊆ F.L
  kj : K ⊆ s.J
  size : R.card = j
  count : R.card+K.card+I.card = r+1
  ind : M.G.IsIndepSet (R:Set V)
  dis : ∀ i ∈ I, Disjoint (F.C i) R
  unique : ∀ x ∈ R, ∀ i ∈ I, ∀ h ∈ I, touch M.G i x → touch M.G h x → i=h
  light : ∀ i ∈ I, ∀ x ∈ R, touch M.G i x → f ≤ M.mass (M.safe (F.C i) R)
  one : ∀ i ∈ K, D+loss ≤ M.mass (M.safe (s.H i) R)
  two : ∀ i ∈ K, ∀ h ∈ K, i ≠ h →
    D+E+loss ≤ M.mass (M.safe (s.H i) R) + M.mass (M.safe (s.H h) R)
  high : u.θ ≤ z
  cheap : ∑ x ∈ R, s.total x ≤ z

variable {s} {I R : Finset V} {K : Finset (Finset V)} {j : ℕ} {z D E f : ℝ} {a : Scale}
  {C : ℝ} {O : Finset V} {B : V → Finset V}
lemma Need.select (n : s.Need I R K j z D E f a.D)
    (fit : Fits a u.a u.m u.w u.V u.p u.A u.N j 1)
    (p : F.Route a O B) (block : ∀ i ∈ O, ∀ x ∈ R, M.deg (F.C i \ B i) x ≤ s.remaining i x)
    (S : Finset V) (dp : 0 < D) (ep : 0 < E) (fp : 0 < f) :
    ∃ Z ⊆ F.Y, Z.card = K.card ∧ (∀ y ∈ Z, 0 < p.t y) ∧
    (∀ x ∈ R, ∀ y ∈ Z, ¬touch M.G x y) ∧
    p.joint.bill (p.fee R (F.specialLaw S R f)) Z ≤
      (F.specialCost S (F.active a O)/f + a.M*(z-u.θ))/D +
      ((∑ i ∈ s.J, M.cross (s.H i) (F.Y \ s.H i)) + p.charge)/(D*E)/2 := by
  let A := fun i => p.trim (M.safe (s.H i) R)
  let g := p.fee R (F.specialLaw S R f)
  have inc (i) : A i ⊆ s.H i := (filter_subset ..).trans (M.safe_sub ..)
  have sub (i) (hi : i ∈ K) : M.safe (s.H i) R ⊆ F.Y :=
    (M.safe_sub ..).trans (s.subY (n.kj hi))
  have hY : K.biUnion A ⊆ F.Y := biUnion_subset.mpr fun i hi =>
    (filter_subset ..).trans (sub i hi)
  have sep : (K:Set (Finset V)).PairwiseDisjoint A := fun i hi l hl e =>
    (s.rows.sep (n.kj hi) (n.kj hl) e).mono (inc i) (inc l)
  have one (i) (hi : i ∈ K) : D ≤ p.left (A i) := by
    unfold A;rw [p.leftTrim]
    linarith only [p.leftBound (sub i hi),n.one i hi]
  have two (i) (hi : i ∈ K) (l) (hl : l ∈ K) (ne : i ≠ l) :
      D+E ≤ p.left (A i) + p.left (A l) := by
    unfold A;rw [p.leftTrim,p.leftTrim]
    have dis := (s.rows.sep (n.kj hi) (n.kj hl) ne).mono
      (M.safe_sub (s.H i) R) (M.safe_sub (s.H l) R)
    linarith only [p.leftPair (sub i hi) (sub l hl) dis,n.two i hi l hl ne]
  have nn : ∀ x, 0 ≤ g x := p.fee_nn R (F.lawNN S R fp)
  obtain ⟨Z,h,card,bill⟩ := p.joint.sample K A sep p.t g p.tn nn dp ep one two
  refine ⟨Z,h.trans hY,card,?_,?_,bill.trans (add_le_add ?_ ?_)⟩
  · intro y hy;obtain ⟨i,_,t⟩ := mem_biUnion.mp (h hy)
    exact (mem_filter.mp t).2
  · intro x hx y hy;obtain ⟨i,_,t⟩ := mem_biUnion.mp (h hy)
    exact (M.safe_mem.mp (mem_filter.mp t).1).2 x hx
  · have b := p.totalFee fit s R S fp n.high n.cheap block
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hY fun x _ _ => mul_nonneg (p.tn x) (nn x))
        M.pos.le).trans b) dp.le
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (p.totalPairs s n.kj (A:=A) (fun i _ => inc i)) (mul_pos dp ep).le) (by norm_num)

omit [Fintype V] in
lemma settle {X P v g : ℝ} (dp : 0 < D) (ep : 0 < E) (fp : 0 < f)
    (joint : X/2+P ≤ C) (test : (C-P)/E+P/f+v+D*g/f^2 < D) :
    (P/f+v)/D + X/(D*E)/2 + g/f^2 < 1 := by
  apply (mul_lt_mul_iff_right₀ dp).mp
  rw [mul_one]
  have eq : D*((P/f+v)/D + X/(D*E)/2 + g/f^2) = X/2/E+P/f+v+D*g/f^2 := by
    field_simp; ring
  rw [eq]
  exact lt_of_le_of_lt (add_le_add_left (add_le_add_left (add_le_add_left
    (div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr joint) ep.le) _) _) _) test

theorem Need.exclude (n : s.Need I R K j z D E f a.D)
    (fit : Fits a u.a u.m u.w u.V u.p u.A u.N j 1)
    (quota : (j:ℝ)*u.lam = a.v) (jn : 1 ≤ j)
    (neg : 2*u.U+(u.η+u.a*(a.Q u.x+j))^2+eps*a.T u.x^2 ≤ 2*C)
    (pos : 2*u.U+u.x^2+eps*a.T u.x^2 ≤ 2*C)
    (dp : 0 < D) (ep : 0 < E) (fp : 0 < f)
    (test : ∀ P : ℝ, 0 ≤ P → (j=1 → a=u.single → P ≤ u.W) →
      (C-P)/E + P/f + a.M*(z-u.θ) + D*(j*((j:ℝ)-1)*u.g/2)/f^2 < D) : False := by
  let S := s.special I R
  let O := I \ S
  have sl : S ⊆ F.L := (s.special_sub ..).trans n.il
  have ol : O ⊆ F.L := sdiff_subset.trans n.il
  have sc : S.card ≤ j := (s.special_card n.unique).trans_eq n.size
  have away (i) (hi : i ∈ O) (x) (hx : x ∈ R) : ¬touch M.G i x :=
    fun t => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,x,hx,t⟩)
  have small (i) (hi : i ∈ O) (x) (hx : x ∈ R) : x ∉ F.B i := fun m =>
    away i hi x hx (mem_filter.mp (F.supp i (ol hi) x m)).2
  choose! H size limit using fun i hi => s.block_many (small i hi) (n.size.symm ▸ quota :
    (R.card:ℝ)*u.lam = a.v)
  let B := fun i => if i ∈ O then H i else ∅
  have bound (i) (_ : i ∈ F.L) : M.mass (B i) ≤ a.v := by
    unfold B;split
    · exact size i ‹_›
    simpa [mass] using fit.vp
  obtain ⟨p⟩ := F.route fit ol bound
  have block (i) (hi : i ∈ O) (x) (hx : x ∈ R) : M.deg (F.C i \ B i) x ≤ s.remaining i x :=
    limit i hi _ (by simp [B,hi]) x hx
  obtain ⟨Z,hz,card,good,safe,bill⟩ := n.select fit p block S dp ep fp
  have full (i) (hi : i ∈ I) : (i ∈ O ∧ ∀ x ∈ R, ¬touch M.G i x) ∨
      (1 ≤ ∑ x ∈ F.C i, F.specialLaw S R f i x) := by
    by_cases h : i ∈ S
    · obtain ⟨x,hx,t⟩ := (mem_filter.mp h).2
      exact .inr (F.lawFull h fp (n.light i hi x hx t))
    have io : i ∈ O := mem_sdiff.mpr ⟨hi,h⟩
    exact .inl ⟨io,away i io⟩
  have v := p.conditional I R Z n.il n.dis n.ind hz good safe (F.specialLaw S R f)
    (F.lawNN S R fp) full (F.lawSafe S R f)
  have cost := (F.lawCost S R fp).trans
    (div_le_div_of_nonneg_right (F.duoBound sl sc jn) (sq_nonneg _))
  obtain ⟨k,nn⟩ := p.spend fit s sl (Nat.cast_le.mpr sc) (disjoint_left.mpr fun _ x y => (mem_sdiff.mp y).2 x) C neg pos
  have w (eq : j=1) (same : a=u.single) : F.specialCost S (F.active a O) ≤ u.W := by
    subst a
    refine s.specialBound sl (sc.trans_eq eq) (fun i hi => ?_) ?_
    · unfold active;split
      · exact (F.load_bounds u.fs hi).1
      exact le_rfl
    refine le_trans (sum_le_sum fun i hi => ?_) (F.loads u.fs zero_lt_one s.dx u.xp.le).1
    unfold active;split
    · exact le_rfl
    exact (F.load_bounds u.fs hi).1
  have smallBill := settle dp ep fp k (test _ nn w)
  have total : (R.card:ℝ) + Z.card + I.card = r+1 := by rw [card];exact_mod_cast n.count
  linarith only [v,bill,cost,smallBill,total]
end CaseA.Model.Frame.State
