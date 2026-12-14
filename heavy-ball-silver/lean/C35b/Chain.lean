import C35b.Motion
import C35b.Interpolate
noncomputable section
namespace C35b
open scoped RealInnerProductSpace
open EuclideanSpace
variable {d : ℕ} {i j : Fin d} {S : List Step}

def basis (i : Fin d) (r : ℝ) : Space d := single i r

@[simp] theorem basis_same (i : Fin d) (r : ℝ) : basis i r i = r :=
  PiLp.single_eq_same _ _ _

theorem basis_apply (i j : Fin d) (r : ℝ) : basis i r j = if j=i then r else 0 :=
  PiLp.single_apply _ _ _ _ _

theorem basis_other (hne : j ≠ i) (r : ℝ) : basis i r j = 0 := by
  rw [basis_apply,ite_eq_right hne]

theorem basis_sub (i : Fin d) (r s : ℝ) : basis i r - basis i s = basis i (r-s) :=
  (PiLp.single_sub _ _).symm

@[simp] theorem basis_zero (i : Fin d) : basis i 0 = 0 := by
  ext j; simp [basis_apply]

@[simp] theorem basis_left (i : Fin d) (r : ℝ) (x : Space d) : ⟪basis i r,x⟫ = r*x i := by
  simp [basis,EuclideanSpace.inner_single_left]

@[simp] theorem basis_right (i : Fin d) (r : ℝ) (x : Space d) : ⟪x,basis i r⟫ = r*x i := by
  rw [real_inner_comm, basis_left]

@[simp] theorem norm_basis (i : Fin d) (r : ℝ) : ‖basis i r‖ = |r| :=
  by
    have hh : ‖basis i r‖^2 = r*r := by rw [← real_inner_self_eq_norm_sq,basis_left,basis_same]
    nlinarith [norm_nonneg (basis i r), abs_nonneg r,sq_abs r]

def iterateHB (S : List Step) (g : Space d → Space d) (x : Space d) : ℕ → Space d × Space d
  | 0 => (x,0)
  | t+1 => advance g (iterateHB S g x t) (step S (t+1))

theorem iter_eq (g : Space d → Space d) (x : Space d) {n : ℕ} (h : n ≤ S.length) :
    iterateHB S g x n = run (S.take n) g x 0 := by
  induction n with
  | zero => simp [iterateHB]
  | succ n ih =>
    have hn : n < S.length := h
    rw [iterateHB,ih hn.le, List.take_succ_eq_append_getElem hn,run_append]
    have he : step S (n+1) = S[n] := by
      simp [step,List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
    rw [he]
    rfl

structure Chain (d : ℕ) (i : Fin d) where
  x : Space d
  start : ‖x‖ ≤ 1
  f : Space d → ℝ
  g : Space d → Space d
  reserve : ∀ y z, f y + ⟪g y,z-y⟫ + ‖g y-g z‖^2 / 2 +
    ((g y) i - (g z) i)^2 / 2 ≤ f z
  zero : f 0 = 0
  nonneg : ∀ y, 0 ≤ f y
  push : ∀ y, g y i ≤ 0

namespace Chain
variable (P : Chain d i)
def X (S : List Step) (t : ℕ) := (iterateHB S P.g P.x t).1
def V (S : List Step) (t : ℕ) := (iterateHB S P.g P.x t).2

theorem identical (Q : Chain d j)
    (hX : Q.x = P.x) (t : ℕ) (h : ∀ k < t, Q.g (P.X S k) = P.g (P.X S k)) :
    Q.X S t = P.X S t ∧ Q.V S t = P.V S t := by
  suffices iterateHB S Q.g Q.x t = iterateHB S P.g P.x t from
    ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  induction t with
  | zero => simp [iterateHB,hX]
  | succ t ih =>
    have h' := h t (Nat.lt_succ_self _)
    unfold X at h'
    rw [iterateHB,iterateHB,ih (fun k hk => h k (by omega)), advance,advance,h']

theorem kick (S : List Step) (j : Fin d) (t : ℕ) :
    P.V S (t+1) j = beta S (t+1)*P.V S t j - eta S (t+1)* P.g (P.X S t) j := by
  simp [V,X,iterateHB,advance,beta,eta]

theorem drift (S : List Step) (j : Fin d) (t : ℕ) :
    P.X S (t+1) j = P.X S t j + P.V S (t+1) j := by
  simp [X,V,iterateHB,advance]

theorem motion (S : List Step) (j : Fin d) (l : ℕ) :
    Motion S l (fun t => P.g (P.X S t) j) (fun t => P.X S t j) (fun t => P.V S t j) :=
  ⟨fun t _ => P.kick S j t,fun t _ => P.drift S j t⟩

theorem forward (S : List Step) (t : ℕ) : 0 ≤ P.V S t i := by
  induction t with
  | zero => simp [V,iterateHB]
  | succ t ih =>
    rw [P.kick]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (eta_pos S _) (P.push _)).trans
      (mul_nonneg (beta_pos S _) ih))

theorem mono (S : List Step) : Monotone (fun t => P.X S t i) := by
  apply monotone_nat_of_le_succ
  intro t
  exact (P.drift S i t).symm ▸ le_add_of_nonneg_right (P.forward S _)

theorem still (S : List Step) (j : Fin d) (hx : P.x j = 0) (hg : ∀ x, P.g x j = 0)
    (t : ℕ) : P.X S t j = 0 ∧ P.V S t j = 0 := by
  induction t with
  | zero => simp [X,V,iterateHB,hx]
  | succ t ih => rw [P.drift,P.kick]; simp [ih.1,ih.2,hg]

theorem uniform (P : Chain d i) (r : Space d → ℝ) (G : Space d → Space d)
    (sm : Smooth r G) (hmin : ∀ x, 0 ≤ r x) (h0 : r 0 = 0) (S : List Step) :
    r (iterateHB S G P.x S.length).1 ≤ worst S := by
  let Q : Problem := ⟨d,by have := i.isLt; omega,r,G,sm,P.x,0,
    fun x => h0.le.trans (hmin x), by simpa using P.start⟩
  have hh := gap_le_worst S Q
  change r (run S G P.x 0).1 - r 0 ≤ _ at hh
  rw [h0,sub_zero] at hh
  rwa [iter_eq G P.x le_rfl,List.take_length]

end Chain
end C35b
