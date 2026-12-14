import C35b.Chain
noncomputable section
namespace C35b
open scoped RealInnerProductSpace
open Finset

def capGrad (D t : ℝ) := min D (max 0 t)
def huber (D t : ℝ) := capGrad D t * t - (capGrad D t)^2 / 2

variable {D L s t : ℝ}
theorem capGrad_zero (hd : 0 ≤ D) (ht : t ≤ 0) : capGrad D t = 0 := by
  rw [capGrad,max_eq_left ht,min_eq_right hd]

theorem huber_zero (hd : 0 ≤ D) (ht : t ≤ 0) : huber D t = 0 := by
  simp [huber,capGrad_zero hd ht]

theorem huber_test (h : 0 ≤ s) (h' : s ≤ D) (t : ℝ) :
    s*t - s^2/2 + (s-capGrad D t)^2/2 ≤ huber D t := by
  unfold huber capGrad
  rcases le_total t 0 with ht|ht
  · rw [max_eq_left ht,min_eq_right (h.trans h')]
    linarith [mul_nonpos_of_nonneg_of_nonpos h ht]
  rw [max_eq_right ht]
  rcases le_total D t with hD|hD
  · rw [min_eq_left hD]
    linarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hD)]
  · rw [min_eq_right hD]; linarith

theorem huber_pos (hd : 0 ≤ D) (t : ℝ) : 0 ≤ huber D t := by
  have ht := huber_test le_rfl hd t
  nlinarith [sq_nonneg (capGrad D t)]

theorem huber_affine (hd : 0 ≤ D) (t : ℝ) : D*t-D^2/2 ≤ huber D t :=
  (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by norm_num))).trans (huber_test hd le_rfl t)

theorem huber_support (hd : 0 ≤ D) (s t : ℝ) :
    huber D s + capGrad D s*(t-s) + (capGrad D s-capGrad D t)^2/2 ≤ huber D t := by
  unfold huber
  have h := huber_test (le_min hd (le_max_left _ s)) (min_le_left D _) t
  unfold huber at h; unfold capGrad at h ⊢
  linarith

namespace Chain
variable {d : ℕ} {i : Fin d} (P : Chain d i)

def endF (D L : ℝ) (x : Space d) := P.f x + huber D (x i - L)/2
def endG (D L : ℝ) (x : Space d) := P.g x + basis i (capGrad D (x i - L)/2)

theorem end_smooth (hd : 0 ≤ D) (L : ℝ) : Smooth (P.endF D L) (P.endG D L) := by
  apply smooth_of_defect
  intro x y
  unfold HeavyBallPEP.RecursiveGluing.coerciveDefect endF endG
  rw [inner_add_left, basis_left,PiLp.sub_apply,add_sub_add_comm (P.g x),basis_sub,
    norm_add_sq_real,basis_right,PiLp.sub_apply,norm_basis,sq_abs]
  have hh := P.reserve x y
  have h := huber_support hd (x i - L) (y i - L)
  linarith [sq_nonneg ((P.g x i-P.g y i)-(capGrad D (x i-L)/2-capGrad D (y i-L)/2))]

variable {S : List Step} {l : ℕ}
theorem until_end (hd : 0 ≤ D) (h : ∀ t < l, P.X S t i ≤ L) :
    iterateHB S (P.endG D L) P.x l = (P.X S l,P.V S l) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have h' : P.endG D L (P.X S l) = P.g (P.X S l) := by
      simp [endG,capGrad_zero hd (sub_nonpos.mpr (h l (by omega)))]
    rw [iterateHB,ih (fun t ht => h t (by omega))]
    unfold X at h'; unfold X V
    rw [iterateHB,advance,advance,h']

theorem finish (hl : l ≤ S.length) (hL : 0 ≤ L) (h : ∀ t < l, P.X S t i ≤ L)
    {M : ℝ} (hm : 0 ≤ M)
    (hv : M ≤ P.X S l i - L + (weight S l - 1) * P.V S l i) :
    M^2 ≤ 4 * worst S * (1 + expense S l S.length) := by
  let B := expense S l S.length
  have hB : 0 ≤ B := expense_pos ..
  let D := M/(1+B)
  have hd : 0 ≤ D := div_nonneg hm (by linarith)
  let G := P.endG D L
  let Z := iterateHB S G P.x
  have hs : Z l = (P.X S l,P.V S l) := P.until_end hd h
  let F (t : ℕ) := G (Z t).1 i
  have hvel : Motion S l F (fun t => (Z t).1 i) (fun t => (Z t).2 i) := by
    constructor <;> intro t ht <;> simp [Z,F,iterateHB,advance,beta,eta]
  have hsum : (∑ j ∈ Ioc l S.length, loadW S S.length j * F (j-1)) ≤ B * (D/2) := by
    unfold B expense
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    have hF : F (j-1) ≤ D/2 := by
      unfold F G endG
      rw [PiLp.add_apply,basis_same]
      linarith [P.push (Z (j-1)).1, show capGrad D ((Z (j-1)).1 i - L) ≤ D from min_le_left _ _]
    have he : loadW S S.length j = force S j := mul_comm _ _
    rw [he]
    exact mul_le_mul_of_nonneg_left hF (force_pos _ _)
  have hz : M-B*(D/2) ≤ (Z S.length).1 i-L := by
    have hh := hvel.pos hl
    rw [hs] at hh
    change (Z S.length).1 i = P.X S l i + (weight S l - 1) * P.V S l i - _ at hh
    linarith
  have hmin (x : Space d) : 0 ≤ P.endF D L x :=
    add_nonneg (P.nonneg _) (div_nonneg (huber_pos hd _) (by norm_num))
  have hzero : P.endF D L 0 = 0 := by
    rw [endF,P.zero, huber_zero hd (by simpa using hL)]; norm_num
  have he : P.f (Z S.length).1 + huber D ((Z S.length).1 i - L)/2 ≤ worst S :=
    P.uniform _ _ (P.end_smooth hd L) hmin hzero S
  have hn : D*(1+B) = M := div_mul_cancel₀ _ (by linarith)
  have hfinal : D^2*(1+B) ≤ 4*worst S := by
    have h0 := huber_affine hd ((Z S.length).1 i-L)
    linarith [mul_le_mul_of_nonneg_left hz hd,P.nonneg (Z S.length).1,
      congrArg (fun u => u*D) hn]
  rw [← hn,mul_pow]
  rw [sq (1+B),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hfinal (by linarith)

end Chain
end C35b
