import C35b.Link
import C35b.Price
noncomputable section
namespace C35b.Bend
variable {d : ℕ} {i j : Fin d} {S : List Step} {e a U W : ℝ} {l k t : ℕ}

structure Entry (P : Chain d i) (S : List Step) (l : ℕ) (e L a z : ℝ) : Prop where
  zpos : 0 < z
  Lpos : 0 ≤ L
  lo : 0 ≤ a
  hi : a ≤ e
  before : ∀ t < l, P.X S t i ≤ L
  x : P.X S l i = L+(1-a)*z
  v : P.V S l i = if l=0 then 0 else z
  clear : ∀ y : Space d, L ≤ y i → P.g y i = 0

structure Extension (P : Chain d i) (Q : Chain d j) (A : Link e) : Prop where
  same : P.x = Q.x
  inactive : ∀ x : Space d, x i ≤ A.L → 0 ≤ x j → Q.g x = P.g x
  g₁ : ∀ x, Q.g x i = P.g x i + A.dx (x i) (x j)
  g₂ : ∀ x, Q.g x j = A.dy (x i) (x j)
  rest : ∀ k, i ≠ k → j ≠ k → ∀ x, Q.g x k = P.g x k

theorem extend (P : Chain d i) (j : Fin d) (ne : i ≠ j) (fresh : ∀ x, P.g x j = 0)
    (A : Link e) : Extension P (attach P j ne fresh A) A := by
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro x hx hy
    obtain ⟨h1,h2,_⟩ := A.zero hx hy
    simp [attach, PairVec, h1,h2]
  · intro x; simp [attach,PairVec,basis_other ne]
  · intro x; simp [attach,PairVec,fresh,basis_other ne.symm]
  · intro k h1 h2 x; simp [attach,PairVec,basis_other h1.symm,basis_other h2.symm]

structure Tracks (Q : Chain d j) (b : Arc S l e a U W) (A : Link e) (i : Fin d) (t : ℕ) : Prop where
  u : Q.X S t i = A.L+2*A.r*(b.u t + W/e)
  w : Q.X S t j = 2*A.r*(W-b.w t)
  v : Q.V S t i = 2*A.r*b.v t
  z : Q.V S t j = -(2*A.r*b.z t)

variable {P : Chain d i} {Q : Chain d j} {b : Arc S l e a U W} {A : Link e}

theorem Tracks.matching (ht : Tracks Q b A i t) (hw : A.W = W) :
    A.dx (Q.X S t i) (Q.X S t j) = A.r*b.p t ∧
    A.dy (Q.X S t i) (Q.X S t j) = -(A.r*b.q t) := by
  have hr := A.hr
  have h2 : (2:ℝ)*A.r ≠ 0 := by positivity
  have hu : A.u (Q.X S t i) = b.u t := by
    rw [Link.u,ht.u,hw,add_sub_cancel_left,mul_div_cancel_left₀ _ h2,add_sub_cancel_right]
  have hv : A.w (Q.X S t j) = b.w t := by
    rw [Link.w,ht.w,hw,mul_div_cancel_left₀ _ h2,sub_sub_cancel]
  let x := Q.X S t i
  let y := Q.X S t j
  have ho : Best e (b.u t) (b.w t) (A.p x y) (A.q x y) := by
    have h := A.opt (Q.X S t i) (Q.X S t j)
    rw [hu,hv] at h
    exact h
  have hc := ho.control (b.opt t)
  have hx : A.p x y = b.p t := by nlinarith [sq_nonneg (A.q x y-b.q t)]
  have hy : A.q x y = b.q t := by nlinarith [sq_nonneg (A.p x y-b.p t)]
  change A.r * A.p x y = _ ∧ -(A.r * A.q x y) = _
  rw [hx,hy]; exact ⟨rfl,rfl⟩

theorem track (h : Entry P S l e A.L a (2*A.r*U)) (extn : Extension P Q A)
    (hw : A.W = W) (hx : P.x j = 0) (hf : ∀ x, P.g x j = 0)
    (ht : l ≤ t) (hu : ∀ k, l ≤ k → k ≤ t → 0 < b.u k + W/e) : Tracks Q b A i t := by
  induction t,ht using Nat.le_induction with
  | base =>
    have he := P.identical (S := S) Q extn.same.symm l
      (fun k hk => extn.inactive _ (h.before k hk) (P.still S j hx hf k).1.ge)
    obtain ⟨hp,hv⟩ := P.still S j hx hf l
    constructor
    · rw [he.1,h.x,b.hu]; ring
    · rw [he.1,hp,b.hw]; ring
    · rw [he.2,h.v,b.hv]; split <;> ring
    · rw [he.2,hv,b.hz]; ring
  | succ t ht ih =>
    have hh := ih (fun k h1 h2 => hu k h1 (by omega))
    obtain ⟨hp,hq⟩ := hh.matching hw
    have h1 := h.clear (Q.X S t) (by
      rw [hh.u]
      exact le_add_of_nonneg_right (mul_nonneg (by have := A.hr; positivity) (hu t ht (by omega)).le))
    have hv : Q.V S (t+1) i = 2*A.r*b.v (t+1) := by
      rw [Q.kick,hh.v,extn.g₁,h1,hp,b.h₁.kick t ht]; ring
    have hz : Q.V S (t+1) j = -(2*A.r*b.z (t+1)) := by
      rw [Q.kick,hh.z,extn.g₂,hq,b.h₂.kick t ht]; ring
    refine ⟨?_,?_,hv,hz⟩
    · rw [Q.drift,hh.u,hv,b.h₁.drift t ht]; ring
    · rw [Q.drift,hh.w,hz,b.h₂.drift t ht]; ring

end C35b.Bend
