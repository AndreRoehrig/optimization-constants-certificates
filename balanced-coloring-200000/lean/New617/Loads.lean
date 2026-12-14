module
public import New617.Frame
public import New617.Flow
@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA

variable {u : Setup} {s : Scale} {j l : ℝ}

/-- Bounds on the excess supply in every prefix of the ordered lists. -/
lemma Fits.prefix_bound (a : Fits s u.a u.m u.w u.V u.p u.A u.N j l)
    {z : ℝ} (lo : u.w ≤ z) (hi : z ≤ u.V) :
    (z+u.p)/(1-z-u.p) ≤ s.D/u.A + s.h * max 0 (z-s.v) := by
  have den : 0 < 1-z-u.p := by linarith only [hi,u.p2]
  have dp := div_nonneg a.dp u.AP.le
  rcases a.small with ⟨v0,d0,lw,hV⟩|⟨pv,slope,drop⟩
  · rw [v0,d0,sub_zero,zero_div,zero_add,max_eq_right (u.wp.le.trans lo),div_le_iff₀ den]
    have h1 := mul_le_mul_of_nonneg_left lw (sub_nonneg.mpr hi)
    have h2 := mul_le_mul_of_nonneg_left hV (sub_nonneg.mpr lo)
    apply le_of_mul_le_mul_left _ (sub_pos.mpr u.vp)
    have g := mul_nonneg (mul_nonneg a.hp.le (sub_nonneg.mpr hi))
      (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr u.vp.le))
    linarith only [h1,h2,g]
  have dv : 0 < 1-s.v-u.p := by linarith only [pv]
  have k : (s.v+u.p)/(1-s.v-u.p) ≤ s.D/u.A := by
    rw [div_le_div_iff₀ dv u.AP]
    linarith only [drop]
  refine le_trans ?_ (add_le_add_left k _)
  rcases le_total z s.v with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),mul_zero,add_zero,div_le_div_iff₀ den dv]
    linarith only [h]
  rw [max_eq_right (sub_nonneg.mpr h),← sub_le_iff_le_add',div_sub_div _ _ den.ne' dv.ne',
    div_le_iff₀ (mul_pos den dv)]
  have t : 1 ≤ s.h*(1-z-u.p)*(1-s.v-u.p) := by
    linarith only [slope,mul_le_mul_of_nonneg_right hi (mul_nonneg a.hp.le dv.le)]
  linarith only [mul_le_mul_of_nonneg_right t (sub_nonneg.mpr h)]

namespace Model.Frame
variable {V : Type*} [Fintype V] {M : Model V} {r : ℕ} (F : M.Frame u r)
abbrev C := singles M.G F.P
def a (i : V) := 1 - M.mass (F.C i)
def d := M.mass F.Y - F.k
def beta := M.phi F.Y - F.k
def load (s : Scale) (i : V) := s.load (F.a i) (M.mass (F.W i))
lemma kpos : 1 ≤ F.k := u.npos.trans F.low
lemma out (i) (hi : i ∈ F.L) : Disjoint (F.B i) F.Y :=
  disjoint_left.mpr fun x hx h => (mem_sdiff.mp (F.cover ▸ h : x ∈ univ \ F.L.biUnion F.B)).2
    (mem_biUnion.mpr ⟨i,hi,hx⟩)
lemma csep : (F.L:Set V).PairwiseDisjoint F.C := M.sep_singles F.P F.L
lemma clq (i) (hi : i ∈ F.L) : M.G.IsClique (F.C i : Set V) :=
  F.light.piv.rowClique i (F.light.sub hi)
lemma a0 {i} (h : i ∈ F.L) : 0 ≤ F.a i := (F.light.size i h).1
lemma a1 {i} (h : i ∈ F.L) : F.a i ≤ u.a := (F.light.size i h).2
variable (fit : Fits s u.a u.m u.w u.V u.p u.A u.N j l)
include fit

lemma load_bounds {i} (hi : i ∈ F.L) :
    0 ≤ F.load s i ∧ F.load s i ≤ s.M := by
  exact ⟨le_max_of_le_left (mul_nonneg fit.hp.le (F.a0 hi)),
    max_le ((mul_le_mul_of_nonneg_left (F.a1 hi) fit.hp.le).trans fit.glob)
      ((mul_le_mul_of_nonneg_left (F.small i hi) fit.bp.le).trans fit.loc)⟩

lemma loads (scale : 0 < l) {x : ℝ} (h : F.d ≤ x) (_p : 0 ≤ x) :
    (∑ i ∈ F.L, F.load s i) ≤ s.Q x ∧
    F.k + j + l * (∑ i ∈ F.L, F.load s i) ≤ s.T x := by
  let D := ∑ i ∈ F.L, F.a i
  let B := ∑ i ∈ F.L, M.mass (F.W i)
  have dn : 0 ≤ D := sum_nonneg fun _ hi => F.a0 hi
  have du : D ≤ u.A := F.deficit
  have lo : (u.N:ℝ) ≤ F.k := Nat.cast_le.mpr F.low
  have cap : D+B ≤ 1-u.m*(F.k-u.N:ℝ)+F.d := F.total
  have slack := mul_nonneg u.mp.le (sub_nonneg.mpr lo)
  have bx := mul_le_mul_of_nonneg_left (show D+B ≤ 1+x by linarith only [cap,h,slack]) fit.bp.le
  constructor
  · have t (i) (hi : i ∈ F.L) : F.load s i ≤
        max s.h s.b * F.a i + s.b * M.mass (F.W i) := by
      refine max_le ?_ ?_
      · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (le_max_left ..) (F.a0 hi))
          (mul_nonneg fit.bp.le (M.mass_nn _))
      exact le_add_of_nonneg_left (mul_nonneg (fit.hp.le.trans (le_max_left ..)) (F.a0 hi))
    have z := sum_le_sum t
    rw [sum_add_distrib,← mul_sum,← mul_sum] at z
    change _ ≤ max s.h s.b * D + s.b * B at z
    unfold Scale.Q
    rcases le_total s.h s.b with m|m
    · rw [max_eq_right m] at z
      linarith only [z,bx,fit.cq]
    rw [max_eq_left m] at z
    linarith only [z,bx,fit.cq',mul_le_mul_of_nonneg_left du (sub_nonneg.mpr m)]
  have t (i) (hi : i ∈ F.L) : l*F.load s i ≤ s.c*(F.a i+M.mass (F.W i)) := by
    have nn := F.a0 hi
    have mn := M.mass_nn (F.W i)
    unfold load Scale.load
    rw [mul_max_of_nonneg _ _ scale.le,mul_add,← mul_assoc,← mul_assoc]
    exact max_le (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right fit.sh nn)
      (mul_nonneg fit.cp.le mn)) (le_add_of_nonneg_of_le (mul_nonneg fit.cp.le nn)
      (mul_le_mul_of_nonneg_right fit.sb mn))
  have z := sum_le_sum t
  rw [← mul_sum,← mul_sum,sum_add_distrib] at z
  change _ ≤ s.c*(D+B) at z
  have k : (F.k:ℝ) ≤ u.N + 1/u.m := by
    exact F.growBound
  have t1 := mul_le_mul_of_nonneg_left cap fit.cp.le
  have t2 := mul_le_mul_of_nonneg_left h fit.cp.le
  unfold Scale.T
  by_cases m : 1 ≤ s.c*u.m
  · linarith only [z,t1,t2,fit.ct,mul_le_mul_of_nonneg_right m (sub_nonneg.mpr lo)]
  have km := mul_le_mul_of_nonneg_left k (sub_nonneg.mpr (le_of_not_ge m))
  have eq : s.c*u.m*(1/u.m) = s.c := by have := u.mp; field_simp
  linarith only [z,t1,t2,km,eq,fit.ct']

theorem serve (i) (hi : i ∈ F.L) (B : Finset V) (bound : M.mass B ≤ s.v) :
    ∃ w : V → V → ℝ, (∀ y z, 0 ≤ w y z) ∧
      (∀ y ∈ F.W i, ∀ z, z ∉ M.options F.P i y \ B → w y z = 0) ∧
      (∀ y ∈ F.W i, ∑ z ∈ F.C i, w y z ≤ 1) ∧
      (∀ z ∈ F.C i, ∑ y ∈ F.W i, w y z ≤ F.load s i) ∧
      M.ρ*(∑ y ∈ F.W i, (1-∑ z ∈ F.C i, w y z)) ≤ F.a i * (s.D/u.A) := by
  let key := fun y => M.mass (M.options F.P i y)
  have den := M.pos
  have non := mul_nonneg (F.a0 hi) (div_nonneg fit.dp u.AP.le)
  have test (y) (hy : y ∈ F.W i) :
      (( (F.W i).filter fun z => key z ≤ key y).card:ℝ) ≤
        F.a i * (s.D/u.A) / M.ρ + F.load s i * (M.options F.P i y \ B).card := by
    let T := (F.W i).filter fun z => key z ≤ key y
    let R := M.options F.P i y \ B
    suffices g : M.mass T ≤ F.a i*(s.D/u.A)+ F.load s i*M.mass R by
      have b : M.ρ*(F.a i*(s.D/u.A)/M.ρ) = F.a i*(s.D/u.A) :=
        mul_div_cancel₀ _ den.ne'
      apply le_of_mul_le_mul_left _ den
      change M.ρ*(T.card:ℝ) ≤ M.ρ * (_ + F.load s i * R.card)
      unfold mass at g
      linarith only [g,b]
    have r : max 0 (key y-s.v) ≤ M.mass R :=
      max_le (M.mass_nn _) ((sub_le_sub_left bound _).trans (M.mass_diff _ _))
    rcases le_total (key y) u.V with small|large
    · have low := (F.keep i hi y hy).le
      have c := F.cdf i hi (key y) ⟨low,small⟩
      have d := mul_le_mul_of_nonneg_left (fit.prefix_bound low small) (F.a0 hi)
      have cost := mul_le_mul (show s.h*F.a i ≤ F.load s i from le_max_left ..)
        r (le_max_left ..) (F.load_bounds fit hi).1
      change M.mass T ≤ F.a i / (1-key y-u.p)*(key y+u.p) at c
      change F.a i *((key y+u.p)/(1-key y-u.p)) ≤ _ at d
      rw [← mul_div_assoc] at d
      rw [div_mul_eq_mul_div] at c
      linarith only [d,c,cost]
    have l : u.V - s.v ≤ M.mass R := le_trans (le_max_of_le_right (sub_le_sub_right large _)) r
    have t := mul_le_mul (show s.b*M.mass (F.W i) ≤ F.load s i from le_max_right ..)
      l (sub_nonneg.mpr fit.vV.le) (F.load_bounds fit hi).1
    linarith only [t,M.mass_mono (show T ⊆ F.W i from filter_subset ..),
      mul_le_mul_of_nonneg_right fit.large (M.mass_nn (F.W i)),non]
  obtain ⟨w,a,b,c,d,h⟩ := load_by_prefix (F.W i) (F.C i)
    (fun y => M.options F.P i y \ B) key (F.load_bounds fit hi).1
    (div_nonneg non den.le) (fun _ _ => sdiff_subset.trans (filter_subset ..)) test
  exact ⟨w,a,b,c,d,(le_div_iff₀' den).mp h⟩
end Model.Frame
end CaseA
