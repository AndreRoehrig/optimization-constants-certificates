import C35b.Lift
noncomputable section
namespace C35b.Grid
open scoped RealInnerProductSpace
variable {D : Grid} {d a n : ℕ} {i j k : Fin d}

def Cone (i k j : Fin d) : Set (Space d) :=
  {z | 0 ≤ z i ∧ z j ≤ 0 ∧ ∀ l, l ≠ i → l ≠ k → l ≠ j → z l = 0}

theorem cone_convex (i k j : Fin d) : Convex ℝ (Cone i k j) := by
  intro x hx y hy a b ha hb _
  obtain ⟨hi,hj,hl⟩ := hx
  obtain ⟨hi',hj',hl'⟩ := hy
  simp only [Cone,Set.mem_ofPred_eq,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha hi) (mul_nonneg hb hi'),add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos ha hj) (mul_nonpos_of_nonneg_of_nonpos hb hj'),?_⟩
  intro l h1 h2 h3
  simp [hl l h1 h2 h3,hl' l h1 h2 h3]

theorem cone_repr {z : Space d} (hz : z ∈ Cone i k j) (H : Axes i k j) :
    z = basis i (z i)+basis k (z k)+basis j (z j) := by
  ext l
  by_cases hi : l = i
  · subst l; simp [basis_other H.ik.ne,basis_other (H.ik.trans H.kj).ne]
  by_cases hk : l = k
  · subst l; simp [basis_other hi,basis_other H.kj.ne]
  by_cases hj : l = j
  · subst l; simp [basis_other hi,basis_other hk]
  simp [basis_other hi,basis_other hk,basis_other hj,hz.2.2 _ hi hk hj]

theorem cone_dot {z : Space d} (hz : z ∈ Cone i k j) (H : Axes i k j) (x : Space d) :
    ⟪z,x⟫ = z i*x i+z k*x k+z j*x j := by
  conv_lhs => rw [cone_repr hz H]
  simp only [inner_add_left,basis_left]

namespace Table
variable (T : Table D a n) (X : Space d) (U : ℝ) (H : Axes i k j)
include H

theorem grad_cone (hu : 0 < U) (t) : T.grad i k j U t ∈ Cone i k j := by
  have hn := (div_pos hu T.Cpos).le
  unfold Cone grad
  simp only [Set.mem_ofPred_eq,PiLp.smul_apply,smul_eq_mul,T.entry H,T.exit H]
  refine ⟨mul_nonneg hn (add_nonneg (T.u.nn t) (T.v.nn t)),mul_nonpos_of_nonneg_of_nonpos hn
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (add_nonneg
      (mul_nonneg T.bpos.le (T.u.nn t)) (mul_nonneg T.cpos.le (T.v.nn t)))) T.Qpos.le),?_⟩
  intro l h1 h2 h3
  simp [vec,basis_other h1,basis_other h2,basis_other h3]

theorem sample (r s) :
    ⟪T.grad i k j U r,T.Z i k j X U s-T.Z i k j X U r⟫ =
      U^2/T.C * (T.u.G r*(T.u.X s-T.u.X r)+T.v.G r*(T.v.X s-T.v.X r)) := by
  unfold grad Z
  rw [add_sub_add_left_eq_sub,← smul_sub,T.lift_sub,real_inner_smul_left,
    real_inner_smul_right,T.dual H]
  ring

theorem norm_grad (r s) :
    ‖T.grad i k j U r-T.grad i k j U s‖^2 =
      U^2/T.C*((T.u.G r-T.u.G s)^2+(T.v.G r-T.v.G s)^2) := by
  unfold grad
  rw [← smul_sub,T.vec_sub,← real_inner_self_eq_norm_sq,real_inner_smul_right,
    real_inner_smul_left,T.inner H]
  have hc := T.Cpos
  field_simp

structure Field (T : Table D a n) (i k j : Fin d) (X : Space d) (U : ℝ) where
  F : Space d → ℝ
  G : Space d → Space d
  support : Supports 2 F G
  cone : ∀ x, G x ∈ Cone i k j
  base : F X = 0
  matchG : ∀ t, a ≤ t → t ≤ n → G (T.Z i k j X U t) = T.grad i k j U t

theorem realize (ha : a ≤ n) (hu : 0 < U) : Nonempty (Field T i k j X U) := by
  let I := {t // t ∈ Finset.Icc a n}
  let l : I := ⟨a,Finset.mem_Icc.mpr ⟨le_rfl,ha⟩⟩
  let : Nonempty I := ⟨l⟩
  let x (z : I) := T.Z i k j X U z.val
  let g (z : I) := T.grad i k j U z.val
  let f (z : I) := U^2/T.C * T.f z.val
  have hi (r s : I) :
      f r+⟪g r,x s-x r⟫+2*‖g r-g s‖^2 ≤ f s := by
    obtain ⟨hr,hr'⟩ := Finset.mem_Icc.mp r.property
    obtain ⟨hs,hs'⟩ := Finset.mem_Icc.mp s.property
    unfold f x g
    rw [T.sample X U H,T.norm_grad U H]
    linarith [mul_le_mul_of_nonneg_left (T.support _ _ hr hr' hs hs')
      (div_nonneg (sq_nonneg U) T.Cpos.le)]
  obtain ⟨F,G,hS,hc,hF,hG⟩ := interpolate x g f (by norm_num) hi
  refine ⟨⟨F,G,hS,fun y => convexHull_min ?_ (cone_convex ..) (hc y),?_,?_⟩⟩
  · rintro _ ⟨t,rfl⟩
    exact T.grad_cone U H hu _
  · have hh := hF l
    change F (T.Z i k j X U a) = U^2/T.C*T.f a at hh
    rwa [(T.start i k j X U).1,T.zero,mul_zero] at hh
  · exact fun t ht ht' => hG ⟨t,Finset.mem_Icc.mpr ⟨ht,ht'⟩⟩

end Table
end C35b.Grid
