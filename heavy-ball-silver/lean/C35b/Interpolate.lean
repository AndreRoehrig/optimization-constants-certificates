import C35b.Smooth
import Mathlib.Analysis.Convex.Topology

/- A finite table of function and gradient values determines an actual smooth convex
   function. The construction constrains all gradients to the convex hull of the samples. -/
noncomputable section
namespace C35b
open Set Filter HeavyBallPEP.RecursiveGluing
open scoped Topology RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Supports (k : ℝ) (f : E → ℝ) (g : E → E) :=
  ∀ x y, f x + ⟪g x, y-x⟫ + k * ‖g x - g y‖^2 ≤ f y

theorem Supports.smooth [CompleteSpace E] {k : ℝ} {f : E → ℝ} {g : E → E}
    (h : Supports k f g) (hk : 1/2 ≤ k) : Smooth f g := by
  apply smooth_of_defect
  intro x y
  unfold coerciveDefect
  linarith [h x y, mul_le_mul_of_nonneg_right hk (sq_nonneg ‖g x - g y‖)]

theorem Supports.lipschitz {k : ℝ} {f : E → ℝ} {g : E → E}
    (h : Supports k f g) (x y : E) : (2*k)*‖g x - g y‖ ≤ ‖x-y‖ := by
  by_cases hz : g x - g y = 0
  · simp [hz]
  have a := h x y
  have b := h y x
  rw [norm_sub_rev (g y) (g x)] at b
  rw [← neg_sub x y, inner_neg_right] at a
  have hc := real_inner_le_norm (g x - g y) (x-y)
  rw [inner_sub_left] at hc
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  linarith

theorem Supports.support {k : ℝ} {f : E → ℝ} {g : E → E}
    (h : Supports k f g) (hk : 0 ≤ k) (x y : E) : f x + ⟪g x, y-x⟫ ≤ f y :=
  (le_add_of_nonneg_right (mul_nonneg hk (sq_nonneg _))).trans (h x y)

def StrongOn (k : ℝ) (D : Set E) (H : E → ℝ) :=
  ∀ z ∈ D, ∀ w ∈ D, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
    H (a • z + b • w) ≤ a * H z + b * H w - k*a*b*‖z-w‖^2

theorem StrongOn.growth {k : ℝ} {D : Set E} {H : E → ℝ} (h : StrongOn k D H)
    (hd : Convex ℝ D) {x z : E} (hz : z ∈ D)
    (hm : IsMaxOn (fun y => ⟪y,x⟫ - H y) D z) {w : E} (hw : w ∈ D) :
    ⟪w,x⟫ - H w + k * ‖z-w‖^2 ≤ ⟪z,x⟫ - H z := by
  let f (t : ℝ) := ⟪w,x⟫ - H w + k * (1-t) * ‖z-w‖^2
  have hc : Continuous f := by unfold f; fun_prop
  have hl : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hc.continuousAt.continuousWithinAt
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≤ ⟪z,x⟫ - H z := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have h1 := sub_nonneg.mpr ht.2.le
    have h2 : 1-t+t=1 := sub_add_cancel _ _
    have h3 := h z hz w hw (1-t) t h1 ht.1.le h2
    have h4 : ⟪(1-t) • z + t • w,x⟫ - H ((1-t) • z + t • w) ≤ ⟪z,x⟫ - H z :=
      hm (hd hz hw h1 ht.1.le h2)
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at h4
    apply le_of_mul_le_mul_right _ ht.1
    unfold f
    linarith
  simpa [f] using le_of_tendsto hl he

theorem conjugate {k : ℝ} {D : Set E} {H : E → ℝ} (hc : IsCompact D)
    (hne : D.Nonempty) (hd : Convex ℝ D) (hH : Continuous H) (hs : StrongOn k D H) :
    ∃ F : E → ℝ, ∃ G : E → E, Supports k F G ∧ (∀ x, G x ∈ D) ∧
      (∀ x, F x = ⟪G x,x⟫ - H (G x)) ∧
      (∀ x, ∀ y ∈ D, ⟪y,x⟫ - H y ≤ F x) := by
  have hmax (x : E) : ∃ z ∈ D, IsMaxOn (fun y => ⟪y,x⟫ - H y) D z :=
    hc.exists_isMaxOn hne ((continuous_id.inner continuous_const).sub hH).continuousOn
  choose G hmem hopt using hmax
  refine ⟨fun x => ⟪G x,x⟫ - H (G x), G, ?_, hmem, fun _ => rfl, fun x _ h => hopt x h⟩
  intro x y
  have h := hs.growth hd (hmem y) (hopt y) (hmem x)
  rw [norm_sub_rev] at h
  rw [inner_sub_right]
  linarith

theorem quadratic_mix (p z w : E) {a b : ℝ} (hab : a+b = 1) :
    ‖a • z + b • w - p‖^2 =
      a*‖z-p‖^2 + b*‖w-p‖^2 - a*b*‖z-w‖^2 := by
  have eq : a • z + b • w - p = a • (z-p) + b • (w-p) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  rw [eq, show z-w = (z-p)-(w-p) by abel]
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [show b = 1-a by linarith]
  ring

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem interpolate (x g : ι → E) (v : ι → ℝ) {k : ℝ} (hk : 0 < k)
    (h : ∀ i j, v i + ⟪g i,x j-x i⟫ + k * ‖g i - g j‖^2 ≤ v j) :
    ∃ F : E → ℝ, ∃ G : E → E, Supports k F G ∧ (∀ y, G y ∈ convexHull ℝ (range g)) ∧
       (∀ i, F (x i) = v i) ∧ ∀ i, G (x i) = g i := by
  let f (i : ι) (z : E) := ⟪z, x i⟫ - v i + k * ‖z - g i‖^2
  let H (z : E) := Finset.univ.sup' Finset.univ_nonempty (fun i => f i z)
  have hle (i : ι) (z : E) : f i z ≤ H z :=
    Finset.le_sup' (fun j => f j z) (Finset.mem_univ i)
  have hc : Continuous H := by
    apply Continuous.finset_sup'_apply (f := f)
    intro i _
    unfold f
    fun_prop
  have hs : StrongOn k (convexHull ℝ (range g)) H := by
    intro z _ w _ a b ha hb hab
    apply Finset.sup'_le
    intro i _
    refine le_trans ?_ (sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left (hle i z) ha)
      (mul_le_mul_of_nonneg_left (hle i w) hb)) le_rfl)
    unfold f
    rw [quadratic_mix _ _ _ hab, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    linear_combination (v i) * hab
  have hi (i : ι) : H (g i) = ⟪g i,x i⟫ - v i := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro j _
      have h' := h i j
      rw [inner_sub_right] at h'
      unfold f
      linarith
    · simpa [f] using hle i (g i)
  obtain ⟨F,G,hS,hG,hF,hmax⟩ := conjugate ((finite_range g).isCompact_convexHull ℝ)
    (range_nonempty g).convexHull (convex_convexHull ℝ _) hc hs
  have he (i : ι) : F (x i) = v i ∧ G (x i) = g i := by
    have hm := hmax (x i) (g i) (subset_convexHull ℝ _ (mem_range_self i))
    rw [hi] at hm
    have ht := hle i (G (x i))
    unfold f at ht
    have hn := mul_nonneg hk.le (sq_nonneg ‖G (x i)-g i‖)
    have hq := hF (x i)
    refine ⟨by linarith, sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
    by_contra hnz
    linarith [mul_pos hk (sq_pos_of_ne_zero hnz)]
  exact ⟨F,G,hS,hG,fun i => (he i).1,fun i => (he i).2⟩

end C35b
