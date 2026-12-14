module

public import C85.Family
public import C85.Template

@[expose] public section
noncomputable section
namespace C85
open Optim.Commutators Cardinal Finset

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
abbrev Op (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] := H →L[ℂ] H

structure Frame (H ι : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  basis : HilbertBasis ι ℂ H
  idx : Vertex × ι ≃ ι

theorem frame_exists (hH : ¬ Module.Finite ℂ H) : ∃ ι : Type, Nonempty (Frame H ι) := by
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ H
  have hi : Infinite ι := by
    rw [← not_finite_iff_infinite]
    intro hf
    let := Fintype.ofFinite ι
    exact hH (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  have h : Nonempty (Vertex × ι ≃ ι) := by
    rw [← Cardinal.eq, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_eq_right (Cardinal.aleph0_le_mk ι)
      ((show #Vertex ≤ ℵ₀ from Cardinal.mk_le_aleph0).trans (Cardinal.aleph0_le_mk ι)) (by simp)
  exact ⟨ι,⟨⟨b,h.some⟩⟩⟩

omit [CompleteSpace H] in
theorem diag_op (b : HilbertBasis ι ℂ H) (a : ι → ℝ)
    {C : ℝ} (hc : 0 ≤ C) (ha : ∀ i, |a i| ≤ C) :
    ∃ D : Op H, ‖D‖ ≤ C ∧ ∀ i, D (b i) = (a i : ℂ) • b i := by
  classical
  have hd (x : H) (i : ι) : ‖a i • b.repr x i‖ ≤ ‖(C • b.repr x) i‖ := by
    rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)
  let L : H →ₗ[ℂ] H :=
    { toFun := fun x => b.repr.symm ⟨fun i => a i • b.repr x i,
        (lp.memℓp (C • b.repr x)).mono' (hd x)⟩
      map_add' := by
        intro x y
        apply b.repr.injective
        simp only [map_add,LinearIsometryEquiv.apply_symm_apply]
        ext i
        simp [smul_add]; rfl
      map_smul' := by
        intro r x
        apply b.repr.injective
        simp only [map_smul,LinearIsometryEquiv.apply_symm_apply, RingHom.id_apply]
        ext i
        simp; ring }
  have hl (x : H) : ‖L x‖ ≤ C * ‖x‖ := by
    change ‖b.repr.symm _‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    refine (lp.norm_mono (y := C • b.repr x) (by norm_num) (hd x)).trans ?_
    rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg hc, LinearIsometryEquiv.norm_map]
  refine ⟨L.mkContinuous C hl, LinearMap.mkContinuous_norm_le _ hc _, fun i => ?_⟩
  apply b.repr.injective
  change b.repr (b.repr.symm _) = _
  rw [LinearIsometryEquiv.apply_symm_apply, map_smul]
  ext j
  change a j • b.repr (b i) j = (a i:ℂ) • b.repr (b i) j
  by_cases he : j = i
  · subst j; simp [HilbertBasis.repr_self,lp.single_apply]
  · simp [HilbertBasis.repr_self,lp.single_apply, he]

theorem perm_op (b : HilbertBasis ι ℂ H) (a : Equiv.Perm ι) :
    ∃ D : Op H, ‖D‖ ≤ 1 ∧ ∀ i, D (b i) = b (a i) := by
  classical
  let U := ((b.orthonormal.comp a a.injective).orthogonalFamily.linearIsometry).comp
    b.repr.toLinearIsometry
  refine ⟨U.toContinuousLinearMap, ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun x => by simp), fun i => ?_⟩
  simp [U, HilbertBasis.repr_self, OrthogonalFamily.linearIsometry_apply_single,
    LinearIsometry.toSpanSingleton_apply]

namespace Frame
variable (F : Frame H ι)

def vec (v : Vertex) (i : ι) : H := F.basis (F.idx (v,i))

omit [CompleteSpace H] in
theorem ext {A B : Op H} (h : ∀ v i, A (F.vec v i) = B (F.vec v i)) : A = B := by
  apply ContinuousLinearMap.ext_on
    (show Dense (Submodule.span ℂ (Set.range F.basis) : Set H) by
      rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, F.basis.dense_span]
      simp)
  rintro _ ⟨j,rfl⟩
  obtain ⟨⟨v,i⟩,rfl⟩ := F.idx.surjective j
  exact h v i

omit [CompleteSpace H] in
theorem diagonal (a : Vertex → ℝ) {C : ℝ} (hc : 0 ≤ C) (ha : ∀ v, |a v| ≤ C) :
    ∃ D : Op H, ‖D‖ ≤ C ∧ ∀ v i, D (F.vec v i) = (a v : ℂ) • F.vec v i := by
  obtain ⟨D,hD,he⟩ := diag_op F.basis (fun j => a (F.idx.symm j).1) hc (fun _ => ha _)
  exact ⟨D,hD,fun v i => by simpa [vec] using he (F.idx (v,i))⟩

theorem perm (a : Equiv.Perm Vertex) :
    ∃ D : Op H, ‖D‖ ≤ 1 ∧ ∀ v i, D (F.vec v i) = F.vec (a v) i := by
  let e := (F.idx.symm.trans (Equiv.prodCongr a (Equiv.refl ι))).trans F.idx
  obtain ⟨D,hD,he⟩ := perm_op F.basis e
  exact ⟨D,hD,fun v i => by simpa [vec,e] using he (F.idx (v,i))⟩

variable {I : Type} [Fintype I] [DecidableEq I]
def pile (I : Type) [Fintype I] : ℝ := (Fintype.card I : ℝ)^2

theorem blocks (e : ℕ × I ≃ Vertex) (a : ℕ → Mat I)
    {C : ℝ} (hc : 0 ≤ C) (ha : ∀ n x y, |a n x y| ≤ C) :
    ∃ D : Op H, ‖D‖ ≤ pile I * C ∧ ∀ n y i,
      D (F.vec (e (n,y)) i) = ∑ x, (a n x y : ℂ) • F.vec (e (n,x)) i := by
  have h (x y : I) : ∃ W : Op H, ‖W‖ ≤ C ∧ ∀ n z i,
      W (F.vec (e (n,z)) i) = if z = y then (a n x z : ℂ) • F.vec (e (n,x)) i else 0 := by
    let f : Vertex → ℝ := fun v =>
      if (e.symm v).2 = y then a (e.symm v).1 x y else 0
    have hf (v : Vertex) : |f v| ≤ C := by
      unfold f; split
      · exact ha ..
      · simpa
    let s := (e.symm.trans (Equiv.prodCongr (Equiv.refl ℕ) (Equiv.swap y x))).trans e
    obtain ⟨D,hD,hd⟩ := F.diagonal f hc hf
    obtain ⟨U,hU,hu⟩ := F.perm s
    refine ⟨U * D, (norm_mul_le ..).trans ((mul_le_mul hU hD (norm_nonneg _)
      zero_le_one).trans (by simp)), fun n z i => ?_⟩
    rw [mul_apply_eq_comp,hd,map_smul,hu]
    by_cases hz : z = y
    · subst z; simp [f,s]
    · simp [f,hz]
  choose W hW hw using h
  refine ⟨∑ x, ∑ y, W x y, ?_, fun n y i => ?_⟩
  · refine (norm_sum_le ..).trans ((sum_le_sum fun x _ =>
      (norm_sum_le ..).trans (sum_le_sum fun y _ => hW x y)).trans ?_)
    simp [pile, pow_two,mul_assoc]
  · simp [hw]

end Frame
end C85
