import C35b.Chain
import C35b.Projection
noncomputable section
namespace C35b.Bend
open scoped RealInnerProductSpace
variable {e : ℝ}

structure Link (e : ℝ) where
  small : Small e
  L : ℝ
  W : ℝ
  r : ℝ
  hL : 0 ≤ L
  hW : 1 ≤ W
  hr : 0 < r

namespace Link
variable (A : Link e)
def u (x : ℝ) := (x-A.L)/(2*A.r)-A.W/e
def w (y : ℝ) := A.W-y/(2*A.r)
def p (x y : ℝ) := (project A.small (A.u x) (A.w y)).1
def q (x y : ℝ) := (project A.small (A.u x) (A.w y)).2
def val (x y : ℝ) := 2*A.r^2 * score (A.u x) (A.w y) (A.p x y) (A.q x y)
def dx (x y : ℝ) := A.r*A.p x y
def dy (x y : ℝ) := -(A.r*A.q x y)

theorem opt (x y : ℝ) : Best e (A.u x) (A.w y) (A.p x y) (A.q x y) := projected ..

theorem zero {x y : ℝ} (hx : x ≤ A.L) (hy : 0 ≤ y) :
    A.dx x y = 0 ∧ A.dy x y = 0 ∧ A.val x y = 0 := by
  have ht := A.hr
  have he := A.small.1
  have hW := zero_lt_one.trans_le A.hW
  have hu : (x-A.L)/(2*A.r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by positivity)
  have hw : e*A.u x + A.w y ≤ 0 := by
    unfold u w
    rw [mul_sub,mul_div_cancel₀ _ he.ne']
    linarith [mul_nonpos_of_nonneg_of_nonpos he.le hu,show 0 ≤ y/(2*A.r) by positivity]
  obtain ⟨hp,hq⟩ := (A.opt x y).zero (sub_nonpos.mpr (hu.trans (by positivity))) hw
  simp [dx,dy,val,hp,hq,score]

theorem off (x : ℝ) {y : ℝ} (hy : 2*A.r*A.W ≤ y) : A.dy x y = 0 := by
  have hr := A.hr
  have hw : A.w y ≤ 0 := sub_nonpos.mpr ((le_div_iff₀' (by positivity)).mpr hy)
  simp [dy, (A.opt x y).off A.small hw]

theorem out (x y : ℝ) : A.dy x y ≤ 0 :=
  neg_nonpos.mpr (mul_nonneg A.hr.le (A.opt x y).q0)

theorem nonneg (x y : ℝ) : 0 ≤ A.val x y := by
  have hh := (A.opt x y).optimal _ _ (zero_allowed e)
  have hz : score (A.u x) (A.w y) 0 0 = 0 := by unfold score; ring
  exact mul_nonneg (by positivity) (hz.ge.trans hh)

theorem support (x y X Y : ℝ) :
    A.val x y + A.dx x y * (X-x) + A.dy x y * (Y-y) +
      (A.dx x y - A.dx X Y)^2 + (A.dy x y - A.dy X Y)^2 ≤ A.val X Y := by
  have hh := score_gap (A.opt X Y) (A.opt x y).toAllowed
  have hr := A.hr
  have hu : 2*A.r*(A.u X - A.u x) = X-x := by unfold u; field_simp; ring
  have hw : 2*A.r*(A.w Y - A.w y) = -(Y-y) := by unfold w; field_simp; ring
  unfold val dx dy
  have h2 := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*A.r^2 by positivity)
  unfold score at h2 ⊢
  linarith [congrArg (fun t => A.r*A.p x y*t) hu,congrArg (fun t => A.r*A.q x y*t) hw]

end Link

variable {d : ℕ} {i j : Fin d}

def PairVec (i j : Fin d) (a b : ℝ) := basis i a + basis j b

theorem reserve_add (P : Chain d i) (j : Fin d) (ne : i ≠ j) (fresh : ∀ x, P.g x j = 0)
    (f dx dy : ℝ → ℝ → ℝ)
    (h : ∀ x y X Y, f x y + dx x y * (X-x) + dy x y * (Y-y) +
      (dx x y - dx X Y)^2 + (dy x y - dy X Y)^2 ≤ f X Y) (x y : Space d) :
    let F := fun z : Space d => P.f z + f (z i) (z j)
    let G := fun z : Space d => P.g z + PairVec i j (dx (z i) (z j)) (dy (z i) (z j))
    F x + ⟪G x,y-x⟫ + ‖G x-G y‖^2/2 + (G x j-G y j)^2/2 ≤ F y := by
  dsimp only [PairVec]
  rw [add_sub_add_comm (P.g x),add_sub_add_comm (basis i _),basis_sub,basis_sub,
    norm_add_sq_real,norm_add_sq_real]
  simp only [inner_add_left,inner_add_right,basis_left,basis_right,PiLp.add_apply,
    PiLp.sub_apply, norm_basis,sq_abs,fresh,basis_other ne.symm,basis_same]
  linarith [h (x i) (x j) (y i) (y j),P.reserve x y,
    sq_nonneg ((P.g x i - P.g y i) - (dx (x i) (x j)-dx (y i) (y j)))]

def attach (P : Chain d i) (j : Fin d) (ne : i ≠ j) (fresh : ∀ x, P.g x j = 0) (A : Link e) :
    Chain d j where
  x := P.x
  start := P.start
  f z := P.f z + A.val (z i) (z j)
  g z := P.g z + PairVec i j (A.dx (z i) (z j)) (A.dy (z i) (z j))
  reserve := reserve_add P j ne fresh A.val A.dx A.dy A.support
  zero := by simpa [P.zero] using (A.zero A.hL le_rfl).2.2
  nonneg z := add_nonneg (P.nonneg z) (A.nonneg _ _)
  push z := by
    rw [PiLp.add_apply,fresh,zero_add,PairVec,PiLp.add_apply,basis_other ne.symm,
        zero_add,basis_same]
    exact A.out _ _

end C35b.Bend
