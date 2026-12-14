module
public import Cutoff298.Pool
public import Cutoff298.Fill
public import New617.Rank
public import New617.Weighted
@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA.Model
variable {V : Type*} [Fintype V] (M : Model V) {r : ℕ}

structure Frame (u : Setup) (r : ℕ) where
  P : Finset V
  L : Finset V
  Y : Finset V
  k : ℕ
  B : V → Finset V
  W : V → Finset V
  light : M.Light u P L r
  hρ : M.ρ ≤ eps
  rate : M.ρ*r=1
  floor : M.Floors r
  hn : Fintype.card V = r^2+1
  count : L.card+k=r
  low : u.N ≤ k
  high : (k:ℝ) ≤ u.K
  growBound : (k:ℝ) ≤ u.N + 1/u.m
  cover : Y = univ \ L.biUnion B
  inc : ∀ i ∈ L, singles M.G P i ⊆ B i
  sep : (L:Set V).PairwiseDisjoint B
  ws : (L:Set V).PairwiseDisjoint W
  supp : ∀ i ∈ L, ∀ x ∈ B i, i ∈ support M.G P x
  only : ∀ i ∈ L, ∀ x ∈ B i, u.σ ≤ M.miss (B i) x →
    ∀ j ∈ L, touch M.G j x → j=i
  more : ∀ i ∈ L, M.mass (B i) ≤ M.mass (singles M.G P i) + (1-M.mass (singles M.G P i))*u.P
  miss : ∀ i ∈ L, ∀ x ∈ B i, M.miss (singles M.G P i) x ≤ u.V
  small : ∀ i ∈ L, M.mass (W i) ≤ u.m
  req : ∀ i ∈ L, ∀ x ∈ Y, touch M.G i x → x ∈ W i
  keep : ∀ i ∈ L, ∀ y ∈ W i, u.w < M.mass (M.options P i y)
  cdf : ∀ i ∈ L, ∀ z ∈ Set.Icc u.w u.V,
    M.mass ((W i).filter fun y => M.mass (M.options P i y) ≤ z)
      ≤ (1-M.mass (singles M.G P i))/(1-z-u.p)*(z+u.p)
  deficit : ∑ i ∈ L, (1-M.mass (singles M.G P i)) ≤ u.A
  total : (∑ i ∈ L, (1-M.mass (singles M.G P i))) + ∑ i ∈ L, M.mass (W i)
    ≤ 1-u.m*(k-u.N:ℝ)+(M.mass Y-k)
  lo : -u.η ≤ M.mass Y-k
  hi : M.mass Y-k ≤ 1

variable {u : Setup} {P T : Finset V}
set_option maxHeartbeats 2400000 in
theorem frame (hr : 200000 ≤ r) (hn : Fintype.card V = r^2+1)
    (rate : M.ρ*r=1) (floor : M.Floors r) (p : Pivots M.G P r)
    (seed : Seed u P T (fun i => 1-M.mass (singles M.G P i))) :
    Nonempty (M.Frame u r) := by
  obtain ⟨nn,defi,tw⟩ := M.deficits p hn rate
  obtain ⟨H,hp,th,paid,limit⟩ := M.grow P (M.twins P) (support M.G P) T u seed.inc seed.size
  let L := P \ H
  let C := singles M.G P
  let I := inside (M.twins P) (support M.G P) H
  have ih : I ⊆ M.twins P := filter_subset ..
  have low : u.N ≤ H.card := seed.size ▸ card_le_card th
  have high : (H.card:ℝ) ≤ u.K := by
    have h := (paid.trans (M.mass_mono ih)).trans tw
    have x := (le_div_iff₀' u.mp).mpr h
    linarith only [x,u.kcap]
  have count : L.card+H.card=r := (card_sdiff_add_card_eq_card hp).trans p.size
  have tiny := M.tiny hr rate
  have sm (i) (h : i ∈ L) := And.intro (nn i (mem_sdiff.mp h).1)
    (seed.light i (sdiff_subset_sdiff Subset.rfl th h))
  have l : M.Light u P L r := ⟨p,sdiff_subset,sm,fun _ a _ b n =>
    M.light_pair u floor.base tiny (M.sep_singles P L a b n)
      (p.rowClique _ (mem_sdiff.mp a).1) (p.rowClique _ (mem_sdiff.mp b).1) (sm _ a) (sm _ b)⟩
  obtain ⟨U,Z,b⟩ := M.pools u l limit
  have clq (i) (h : i ∈ L) := p.rowClique i (l.sub h)
  have dis (i j) (hj : j ∈ L) : Disjoint (C i) (U j ∪ Z j) :=
    disjoint_left.mpr fun _ m n => M.other_single i m (b.tw j hj _ n).1
  have alloc (i) (h : i ∈ L) :=
    M.fill u floor.base tiny rate (clq i h) (sm i h).1 (sm i h).2
      ((dis i i h).mono_right subset_union_left) ((dis i i h).mono_right subset_union_right)
      (b.dis i h) (b.early i h)
  choose! Q qz qcap qgood qkeep qcdf using alloc
  let X (i) := U i ∪ Q i
  let B (i) := C i ∪ X i
  let W (i) := Z i \ Q i
  let Y := univ \ L.biUnion B
  have em (i) (h : i ∈ L) : X i ⊆ U i ∪ Z i :=
    union_subset_union Subset.rfl (qz i h)
  have wm (i) : W i ⊆ U i ∪ Z i := sdiff_subset.trans subset_union_right
  have dc (i j) (hj : j ∈ L) := (dis i j hj).mono_right (em j hj)
  have inc (i) (_ : i ∈ L) : C i ⊆ B i := subset_union_left
  have sep : (L:Set V).PairwiseDisjoint B := by
    intro i a j c ne
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr
      ⟨M.sep_singles P L a c ne,dc i j c⟩,
      disjoint_union_right.mpr ⟨(dc j i a).symm,(b.sep a c ne).mono (em i a) (em j c)⟩⟩
  have outside (i) (h : i ∈ L) : Disjoint (B i) Y :=
    disjoint_left.mpr fun x m n => (mem_sdiff.mp n).2 (mem_biUnion.mpr ⟨i,h,m⟩)
  have defle : (∑ i ∈ L, (1-M.mass (C i))) ≤ u.A :=
    (sum_le_sum_of_subset_of_nonneg (show L ⊆ P \ T from sdiff_subset_sdiff Subset.rfl th)
      (fun i m _ => nn _ (mem_sdiff.mp m).1)).trans seed.budget
  have eq (i) (h : i ∈ L) : M.mass (B i) = M.mass (C i)+M.mass (X i) := M.mass_add (dc i i h)
  have tot : M.mass Y + ∑ i ∈ L, M.mass (B i) = (L.card:ℝ)+H.card+M.ρ := by
    dsimp only [Y]
    rw [M.mass_sub (subset_univ _), M.mass_sum sep,M.totalmass hn rate,
      sub_add_cancel,← Nat.cast_add,count]
  have ord : M.mass Y-H.card = M.ρ+(∑ i ∈ L, (1-M.mass (C i))) - ∑ i ∈ L, M.mass (X i) := by
    rw [sum_congr rfl eq,sum_add_distrib] at tot
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul];linarith only [tot]
  have combined : (∑ i ∈ L, M.mass (X i)) + (∑ i ∈ L, M.mass (W i)) + M.mass I ≤ 1 := by
    let D := fun i => U i ∪ Z i
    have sub : L.biUnion D ∪ I ⊆ M.twins P :=
      union_subset (biUnion_subset.mpr fun i h => fun _ t => (b.tw i h _ t).1) ih
    have ap : Disjoint (L.biUnion D) I := by
      refine (disjoint_biUnion_left ..).mpr fun i h => disjoint_left.mpr fun x a v => ?_
      exact (mem_sdiff.mp h).2 ((mem_filter.mp v).2 (b.tw i h x a).2)
    have cut (i) (h : i ∈ L) : M.mass (D i) = M.mass (X i)+M.mass (W i) := by
      dsimp only [D,X,W]
      rw [M.mass_add (b.dis i h),M.mass_add ((b.dis i h).mono_right (qz i h)),M.mass_sub (qz i h)]
      ring
    have z := (M.mass_mono sub).trans tw
    rw [M.mass_add ap, M.mass_sum b.sep,sum_congr rfl cut,sum_add_distrib] at z
    exact z
  have pair : (∑ i ∈ L, (1-M.mass (C i))) + ∑ i ∈ L, M.mass (W i) ≤
      1-u.m*(H.card-u.N:ℝ)+(M.mass Y-H.card) := by
    change u.m*_ ≤ M.mass I at paid
    linarith only [paid,combined,ord,M.pos]
  have lo : -u.η ≤ M.mass Y-H.card := by
    have h := sum_le_sum qcap
    rw [← sum_mul] at h
    change (∑ i ∈ L, M.mass (X i)) ≤ (∑ i ∈ L, (1-M.mass (C i))) *u.P at h
    linarith only [h,ord,u.eta,M.pos,mul_le_mul_of_nonneg_right defle (sub_nonneg.mpr u.pmin)]
  have hi : M.mass Y-H.card ≤ 1 := by
    have t : (∑ i ∈ L, (1-M.mass (C i))) ≤ 1-M.ρ :=
      (sum_le_sum_of_subset_of_nonneg (show L ⊆ P from sdiff_subset) (fun i m _ => nn i m)).trans defi
    linarith only [t,ord,sum_nonneg (s:=L) fun i _ => M.mass_nn (X i)]
  have miss0 (i) (h : i ∈ L) (x) (a : x ∈ C i) : M.miss (C i) x = 0 := by
    rw [M.miss_sum,sum_eq_zero]; norm_num
    intro y hy
    have adj : touch M.G x y := or_iff_not_imp_left.mpr (clq i h a hy)
    simp [cl,adj]
  refine ⟨⟨P,L,Y,H.card,B,W,l,tiny,rate,floor,hn,count,low,high,by linarith only [(le_div_iff₀' u.mp).mpr ((paid.trans (M.mass_mono ih)).trans tw)],rfl,inc,sep,
    fun i a j c n => (b.sep a c n).mono (wm i) (wm j),?_,?_,?_,?_,?_,?_,?_,?_,
    defle,pair,lo,hi⟩⟩
  · intro i h x hx
    rcases mem_union.mp hx with t|t
    · rw [(mem_filter.mp t).2];simp
    exact (b.tw i h x (em i h t)).2
  · intro i h x hx hm j hj jt
    have sm' := mul_le_mul_of_nonneg_right (sm i h).2 (zero_le_one.trans u.pmin)
    have big : u.w < M.miss (C i) x := by
      have z : M.mass (X i) ≤ _ := qcap i h
      have m := M.deg_mono (inc i h) x
      unfold miss at hm ⊢
      rw [eq i h] at hm
      change M.mass (X i) ≤ (1-M.mass (C i))*u.P at z
      linarith only [sm',z,m,hm,u.lowPt]
    have qx : x ∈ Q i := by
      rcases mem_union.mp hx with t|t
      · exact False.elim ((not_le.mpr big) ((miss0 _ h _ t).le.trans u.wp.le))
      rcases mem_union.mp t with t|t
      · exact False.elim ((not_le.mpr big) (b.early _ h _ t))
      exact t
    have xz := qz i h qx
    have t : x ∈ U i ∪ Z i := mem_union_right _ xz
    have none (a) (ha : a ∈ L) : x ∉ U a := by
      by_cases k : i = a
      · subst a; exact disjoint_right.mp (b.dis i h) xz
      exact fun k' => disjoint_left.mp (b.sep h ha k) t (mem_union_left _ k')
    exact by
      by_contra ne
      exact disjoint_left.mp (b.sep h hj (Ne.symm ne)) t
        (mem_union_right _ (b.rem x (b.tw _ h _ t).1 none j hj (mem_filter.mpr ⟨l.sub hj,jt⟩)))
  · intro i h
    rw [eq _ h]
    exact add_le_add_right (qcap i h) _
  · intro i h x hx
    rcases mem_union.mp hx with t|t
    · exact (miss0 i h x t).le.trans (u.wp.trans u.vp).le
    exact qgood i h x t
  · exact fun i h => (M.mass_mono sdiff_subset).trans (b.pool i h)
  · intro i h x hx t
    have m : i ∈ support M.G P x := mem_filter.mpr ⟨l.sub h,t⟩
    have n : (support M.G P x).card ≠ 1 := by
      intro one
      have e : {i} = support M.G P x :=
        eq_of_subset_of_card_le (singleton_subset_iff.mpr m) (by simp [one])
      exact disjoint_left.mp (outside i h) (inc i h (mem_filter.mpr ⟨mem_univ _,e.symm⟩)) hx
    have two : x ∈ M.twins P := mem_filter.mpr ⟨mem_univ _,by
      have := p.floor x;have := p.ceil x;omega⟩
    have none (j) (hj : j ∈ L) : x ∉ U j :=
      fun e => disjoint_left.mp (outside j hj) (mem_union_right _ (mem_union_left _ e)) hx
    exact mem_sdiff.mpr ⟨b.rem x two none i h m,
      fun e => disjoint_left.mp (outside i h) (mem_union_right _ (mem_union_right _ e)) hx⟩
  · intro i h y hy
    rw [M.option_mass]
    exact qkeep i h y hy
  intro i h z hz
  refine (M.mass_mono ?_).trans (qcdf i h z hz)
  intro y hy
  obtain ⟨hy,t⟩ := mem_filter.mp hy
  rw [M.option_mass] at t
  exact mem_filter.mpr ⟨hy,t⟩
end CaseA.Model
