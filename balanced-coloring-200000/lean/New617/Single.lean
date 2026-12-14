module
public import New617.Tests
public import New617.Close
@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA.Model.Frame.State
set_option maxHeartbeats 1600000
variable {V : Type*} [Fintype V] {M : Model V} {r : ℕ} {u : Setup} {F : M.Frame u r} (s : F.State)

lemma single (a : V ⊕ Finset V) (ha : a ∈ s.U) (x) (hx : x ∈ s.row a)
    (poor : s.total x < M.miss (s.row a) x) : M.miss (s.row a) x < u.σ := by
  by_contra! h
  let z := M.miss (s.row a) x
  have z0 : u.σ ≤ z := h
  have b : s.total x < z := poor
  have theta : u.θ ≤ z := by linarith only [u.θl,u.θs,z0,show 0 < eps by norm_num [eps]]
  have sum : ∑ y ∈ ({x} : Finset V), s.total y ≤ z := by simpa using b.le
  have count : ({x}:Finset V).card + s.J.card + F.L.card = r+1 := by
    rw [card_singleton];have := s.count;omega
  have ind : M.G.IsIndepSet (({x}:Finset V):Set V) := by
    intro y hy t ht n
    exact (n ((mem_singleton.mp hy).trans (mem_singleton.mp ht).symm)).elim
  have upper (i) (hi : i ∈ s.J) (out : x ∉ s.H i) : M.deg (s.H i) x ≤ z+u.γ := by
    rcases le_total (u.σ+u.γ) (M.deg (s.H i) x) with small|small
    · have f := s.credit_le (inr_mem_disjSum.mpr hi) x
      rw [s.heavy_credit out small] at f
      linarith only [f,b]
    linarith only [small,z0]
  have floor (i) (hi : i ∈ s.J) (out : x ∉ s.H i) :
      1-u.minus-u.γ-z ≤ M.mass (M.safe (s.H i) {x}) := by
    rw [M.safe_one,Model.miss]
    linarith only [s.low hi,upper i hi out]
  cases a with
  | inl i =>
    have ip := inl_mem_disjSum.mp ha
    have hm : u.σ ≤ M.miss (F.B i) x := h
    have val : z ≤ M.miss (F.C i) x + u.a*u.P := by
      have a : M.mass (F.B i) ≤ M.mass (F.C i)+(1-M.mass (F.C i))*u.P := F.more i ip
      have d : M.deg (F.C i) x ≤ M.deg (F.B i) x := M.deg_mono (F.inc i ip) x
      have e : 1-M.mass (F.C i) ≤ u.a := F.a1 ip
      change M.miss (F.B i) x ≤ _
      unfold Model.miss
      linarith only [a,d,mul_le_mul_of_nonneg_right e (zero_le_one.trans u.pmin)]
    have hi : z ≤ u.V+u.a*u.P := val.trans (add_le_add_left (F.miss i ip x hx) _)
    have outside (j) (hj : j ∈ s.J) : x ∉ s.H j :=
      fun m => disjoint_left.mp (F.out i ip) hx (s.subY hj m)
    have unique (t) (ht : t ∈ F.L) := F.only i ip x hx hm t ht
    have w : u.w < M.miss (F.C i) x := by linarith only [u.lowPt,val,z0]
    refine Need.onePoint (s:=s) (I:=F.L) (R:={x}) (K:=s.J) ?_ (lightTest z0 hi)
    refine ⟨Subset.rfl,Subset.rfl,card_singleton _,count,ind,?_,?_,?_,?_,?_,theta,sum⟩
    · intro j hj
      rw [disjoint_singleton_right]
      intro m
      have hj' := unique j hj (mem_filter.mp (F.supp j hj x (F.inc _ hj m))).2
      subst j
      have empty : M.safe (F.C i) {x} = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y hy
        obtain ⟨hy,out⟩ := M.safe_mem.mp hy
        exact out x (mem_singleton_self _) (or_iff_not_imp_left.mpr fun n =>
          F.clq i ip m hy n)
      have t := M.safe_one (F.C i) x
      rw [empty,mass,card_empty,Nat.cast_zero,mul_zero] at t
      linarith only [t,w,u.wp]
    · intro y hy j hj k hk
      rw [mem_singleton.mp hy]
      exact fun t e => (unique j hj t).trans (unique k hk e).symm
    · intro j hj y hy
      rw [mem_singleton.mp hy,M.safe_one]
      intro t
      rw [unique j hj t]
      linarith only [val]
    · intro j hj
      linarith only [floor j hj (outside j hj)]
    intro j hj k hk _
    linarith only [floor j hj (outside j hj),floor k hk (outside k hk)]
  | inr i =>
    have ip := inr_mem_disjSum.mp ha
    have xy := s.subY ip hx
    have own : M.miss (s.H i) x = z := rfl
    have hi : z ≤ 1+u.plus := by
      rw [← own,Model.miss]
      exact (sub_le_self _ (M.deg_nn ..)).trans (s.high ip)
    let E := max z (1-u.minus-u.γ-z)
    have large (j) (hj : j ∈ s.J) (n : i ≠ j) :
        E ≤ M.mass (M.safe (s.H j) {x}) := by
      refine max_le ?_ (floor j hj (fun m => disjoint_left.mp (s.rows.sep ip hj n) hx m))
      rw [M.safe_one,← own]
      exact s.move i ip j hj n x hx
    have all (j) (hj : j ∈ s.J) : z ≤ M.mass (M.safe (s.H j) {x}) := by
      by_cases n : i=j
      · rw [← n,M.safe_one,own]
      exact (le_max_left ..).trans (large j hj n)
    refine Need.onePoint (s:=s) (I:=F.L) (R:={x}) (K:=s.J) ?_ (heavyTest z0 hi)
    refine ⟨Subset.rfl,Subset.rfl,card_singleton _,count,ind,?_,?_,?_,?_,?_,theta,sum⟩
    · exact fun j hj => disjoint_singleton_right.mpr fun m => disjoint_left.mp (F.outside j hj) m xy
    · intro y hy j hj k hk
      rw [mem_singleton.mp hy]
      exact fun t e => F.uniqueW hj hk (F.req j hj x xy t) (F.req k hk x xy e)
    · intro j hj y hy
      rw [mem_singleton.mp hy,M.safe_one]
      intro t
      have e := F.keep j hj x (F.req j hj x xy t)
      rw [M.option_mass] at e
      refine max_le e.le ?_
      have d : M.deg (F.C j) x ≤ z+u.ξ := by
        rcases le_total u.lam (M.deg (F.C j) x) with h|h
        · have f := s.credit_le (inl_mem_disjSum.mpr hj) x
          rw [s.light_credit (fun m => disjoint_left.mp (F.out j hj) m xy) h] at f
          linarith only [f,b]
        linarith only [h,u.θs,z0]
      have a : 1-M.mass (F.C j) ≤ u.a := F.a1 hj
      change _ ≤ M.miss (F.C j) x
      unfold Model.miss
      linarith only [a,d]
    · intro j hj;linarith only [all j hj]
    intro j hj k hk n
    change z-u.single.D+E+u.single.D ≤ _
    by_cases e : i=j
    · linarith only [large k hk (e.symm ▸ n),all j hj]
    linarith only [large j hj e,all k hk]
end CaseA.Model.Frame.State
