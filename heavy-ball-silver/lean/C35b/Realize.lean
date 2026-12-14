import C35b.Block
noncomputable section
namespace C35b
open Grid Finset
open scoped RealInnerProductSpace
variable {S : List Step} {l h d a n t : ℕ} {U : ℝ} {i k j : Fin d}

namespace Available
variable {P : Chain d i} (M : Available P S l a U) (H : Axes i k j)
  {T : (grid S l).Table a n} (F : T.Field i k j (P.X S a) U)
include M H
theorem free_inner (ha : a ≤ t) (ht : t ≤ n) :
    P.g (T.Z i k j (P.X S a) U t) = 0 := by
  let y := T.Z i k j (P.X S a) U t
  have he : ⟪P.g y,y-P.X S a⟫ = P.g y i*(y i-P.X S a i) := by
    have hk := (M.free.fresh k H.ik).2
    have hj := (M.free.fresh j (H.ik.trans H.kj)).2
    unfold y Grid.Table.Z Grid.Table.lift
    rw [add_sub_cancel_left,real_inner_smul_right,inner_sub_right,basis_right,
      real_inner_smul_right,real_inner_comm (T.vec ..),T.dot,hk,hj]
    simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,basis_same,T.entry H]
    ring
  apply P.release M.at_rest
  rw [he]
  exact mul_nonpos_of_nonpos_of_nonneg (P.push _) (sub_nonneg.mpr (T.rise _ _ H M.pos ha ht))

theorem before {Q : Chain d j} (ha : a ≤ n) (hx : Q.x = P.x) (hg : ∀ x, Q.g x = P.g x + F.G x) :
    Q.X S a = P.X S a ∧ Q.V S a = P.V S a := by
  apply P.identical Q hx
  intro t ht
  have hv (z) (hz : i < z) : P.X S t z = P.X S a z := by
    obtain ⟨h1,h2⟩ := M.free.fresh z hz
    rw [(P.still S z h1 h2 t).1,(P.still S z h1 h2 a).1]
  rw [hg,(F.dormant H ha (P.mono S ht.le) (hv k H.ik) (hv j (H.ik.trans H.kj))).2,add_zero]

theorem follow {Q : Chain d j} (K : Block S l h) (hl : l ≤ a) (hn : n ≤ h)
    (hx : Q.x = P.x) (hg : ∀ x, Q.g x = P.g x + F.G x)
    (ha : a ≤ t) (ht : t ≤ n) :
    Q.X S t = T.Z i k j (P.X S a) U t ∧
    Q.V S t = clockRate S l t • T.W i k j U t ∧
    Q.g (Q.X S t) = T.grad i k j U t := by
  have h0 : Q.X S t = T.Z i k j (P.X S a) U t ∧ Q.V S t = clockRate S l t • T.W i k j U t := by
    induction t,ha using Nat.le_induction with
    | base =>
      rw [(T.start i k j (P.X S a) U).1,(T.start i k j (P.X S a) U).2,← M.moving]
      exact M.before H F ht hx hg
    | succ t ha ih =>
      obtain ⟨hX,hV⟩ := ih (by omega)
      have hv : Q.V S (t+1) = clockRate S l (t+1) • T.W i k j U (t+1) := by
        rw [Q.vkick,hg,hX,hV,M.free_inner H ha (by omega),zero_add,F.matchG t ha (by omega),
          smul_smul,K.next_rate (by omega) (by omega),T.kick,smul_sub,smul_smul,grid_mass]
      rw [Q.xdrift,hv,hX,T.drift,grid_step]
      exact ⟨rfl,rfl⟩
  exact ⟨h0.1,h0.2,by rw [hg,h0.1,M.free_inner H ha ht,zero_add,F.matchG t ha ht]⟩

theorem transfer (K : Block S l h) (hl : l ≤ a) (hn : n ≤ h) (ha : a < n)
    (hc : j.val ≤ 2*n) (T : (grid S l).Table a n) :
    ∃ Q : Chain d j, Available Q S l n (U*T.Q) := by
  obtain ⟨F⟩ := T.realize (P.X S a) U H ha.le M.pos
  have hz (z) (h : i < z) : P.X S a z = 0 :=
    (P.still S z (M.free.fresh z h).1 (M.free.fresh z h).2 a).1
  let Q := F.append P H M.free ha.le M.reached (hz k H.ik) (hz j (H.ik.trans H.kj))
  have hg (x) : Q.g x = P.g x + F.G x := rfl
  obtain ⟨_,hv,hr⟩ := M.follow H F K hl hn rfl hg ha.le le_rfl
  refine ⟨Q,⟨?_,hc,mul_pos M.pos T.Qpos,?_,hr.trans (T.grad_zero i k j U).2,?_⟩⟩
  · constructor
    intro z hj
    have hi := (H.ik.trans H.kj).trans hj
    obtain ⟨hx,hg'⟩ := M.free.fresh z hi
    refine ⟨hx,fun x => ?_⟩
    rw [hg,PiLp.add_apply,hg',(F.cone x).2.2 z hi.ne' (H.kj.trans hj).ne' hj.ne',add_zero]
  · have he : Q.X S 0 j = 0 := (M.free.fresh j (H.ik.trans H.kj)).1
    exact he.symm.le.trans (Q.mono S (Nat.zero_le n))
  · rw [hv,T.finish]
end Available

theorem Attain.transfer (M : Attain S l a U) (K : Block S l h) (hl : l ≤ a)
    (hn : n ≤ h) (ha : a < n) (T : (grid S l).Table a n) : Attain S l n (U*T.Q) := by
  obtain ⟨i,P,hP⟩ := M
  have hp := hP.count
  have hk := K.len
  let k : Fin (dim S) := ⟨i.val+1,by unfold dim; omega⟩
  let j : Fin (dim S) := ⟨i.val+2,by unfold dim; omega⟩
  have hx : Axes i k j := ⟨show i.val < i.val+1 by omega, show i.val+1 < i.val+2 by omega⟩
  exact ⟨j,hP.transfer hx K hl hn ha (show i.val+2 ≤ 2*n by omega) T⟩
end C35b
