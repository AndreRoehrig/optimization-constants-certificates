module

public import C85.Bounds

@[expose] public section
noncomputable section
namespace C85
open Finset PowerSeries Optim.Commutators
open scoped ComplexOrder
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {n : ℕ} {q R : ℝ} {u v : Op H} {b : Fin n → Op H}

theorem error_bound (hn : 2 ≤ n) (hq : 1 ≤ q) (hr : 1 ≤ R)
    (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (hb : ∀ i, ‖b i‖ ≤ q^(n-i.val))
    (hrow : ∀ i : Fin n, 0 < i.val → templateResidual (by omega) 1 u v b i = 0) :
    ‖Optim.Commutators.commutator
      (matrixSimilarity (mu q) (templateD (by omega) 1 u v b))
      (matrixSimilarity (mu q) (templateX (by omega) 1 b)) - 1‖ ≤
        24 * R * q^2 * (1/2:ℝ) ^ n := by
  have hn' : 0 < n := by omega
  have hm : mu q ≠ 0 := by unfold mu; positivity
  have he (D X : CStarMatrix (Fin n) (Fin n) (Op H)) :
      Optim.Commutators.commutator (matrixSimilarity (mu q) D) (matrixSimilarity (mu q) X) =
      matrixSimilarity (mu q) (Optim.Commutators.commutator D X) := by
    rw [Optim.Commutators.commutator, Optim.Commutators.commutator,
      matrixSimilarity_sub,matrixSimilarity_mul _ hm,matrixSimilarity_mul _ hm]
  rw [he,commutator_templateD_templateX _ hn _ one_ne_zero,matrixSimilarity_add,
    matrixSimilarity_one hn' _ hm, matrixSimilarity_lastColumn,add_sub_cancel_left]
  refine (norm_lastColumn_le hn' _).trans ?_
  let i : Fin n := ⟨0, by omega⟩
  rw [sum_eq_single i]
  · rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left (corner hn hq hr hu hv hb) (norm_nonneg _)).trans ?_
    have hi := weight hq i
    change ‖similarityWeight (mu q) i‖ * q^(n-0) = q*(1/2:ℝ)^(n-1-0) at hi
    simp only [tsub_zero] at hi
    have e : (1/2:ℝ)^n = (1/2:ℝ)^(n-1)*(1/2) := by
      rw [← pow_succ,Nat.sub_add_cancel hn']
    calc
      _ = (5*R*q)*(‖similarityWeight (mu q) i‖*q^n) := by ring
      _ = 10*R*q^2*(1/2:ℝ)^n := by rw [hi,e]; ring
      _ ≤ _ := by gcongr; norm_num
  · intro j _ hj
    have hj' : 0 < j.val := by
      by_contra! h
      exact hj (Fin.ext (Nat.eq_zero_of_le_zero h))
    simp [hrow j hj']
  · simp

theorem transfer [Nontrivial H] (hH : ¬ Module.Finite ℂ H)
    (hn : 2 ≤ n) (hq : 1 ≤ q) (hr : (n:ℝ) ≤ R)
    (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (hb : ∀ i, ‖b i‖ ≤ q^(n-i.val))
    (hrow : ∀ i : Fin n, 0 < i.val → templateResidual (by omega) 1 u v b i = 0) :
    ∃ D X : Op H, ‖Optim.Commutators.commutator D X - 1‖ ≤
      24*R*q^2*(1/2:ℝ)^n ∧ ‖D‖ * ‖X‖ ≤ 24*R*q^2 := by
  let Dm := matrixSimilarity (mu q) (templateD (by omega) 1 u v b)
  let Xm := matrixSimilarity (mu q) (templateX (by omega) 1 b)
  obtain ⟨s,hs⟩ := exists_cuntzFamily_fin n (by omega) hH
  refine ⟨hs.collapse Dm,hs.collapse Xm,?_,?_⟩
  · have e : hs.collapse (Optim.Commutators.commutator Dm Xm - 1) =
        Optim.Commutators.commutator (hs.collapse Dm) (hs.collapse Xm) - 1 := by
      change hs.collapseStarAlgHom _ = _
      simp only [Optim.Commutators.commutator,map_sub,map_mul,map_one]
      rfl
    rw [← e,hs.norm_collapse]
    have h1 : 1 ≤ R := le_trans (by exact_mod_cast (by omega : 1 ≤ n)) hr
    exact error_bound hn hq h1 hu hv hb hrow
  · rw [hs.norm_collapse,hs.norm_collapse]
    exact norms hn hq hr hu hv hb

/-- An exponential error for any integer exponent denominator K. -/
theorem quantitative (K : ℕ) (hK : 1 ≤ K) :
    ∃ A : ℝ, 1 ≤ A ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ¬Module.Finite ℂ H → ∀ n : ℕ, 2 ≤ n → ∀ p : ℝ, 1 ≤ p → (n:ℝ) ≤ p^K →
      ∃ D X : Op H, ‖Optim.Commutators.commutator D X - 1‖ ≤ A*n*p^2*(1/2:ℝ)^n ∧
        ‖D‖ * ‖X‖ ≤ A*n*p^2 := by
  obtain ⟨C,hC,g⟩ := gauge_exists K hK
  refine ⟨24*C^3,one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hC),?_⟩
  intro H _ _ _ hH n hn p hp hpn
  have : Nontrivial H := not_subsingleton_iff_nontrivial.mp
    (fun h => hH (by have := h; infer_instance))
  obtain ⟨u,v,w,f,hu,hv,he⟩ := g H hH n (by omega) p hp hpn
  have hq := one_le_mul_of_one_le_of_one_le hC hp
  have hR : (n:ℝ) ≤ (n:ℝ)*C := le_mul_of_one_le_right (by positivity) hC
  have hn' : 0 < n := by omega
  have hu' : ‖(n:ℂ) • u‖ ≤ (n:ℝ)*C := by
    rw [norm_smul,Complex.norm_natCast]; gcongr
  have hv' : ‖(n:ℂ) • v‖ ≤ (n:ℝ)*C := by
    rw [norm_smul,Complex.norm_natCast]; gcongr
  have hb (i : Fin n) : ‖col n f i‖ ≤ (C*p)^(n-i.val) := by
    rw [col,norm_neg]; exact he.2.1 _ (by omega)
  rw [show 24*C^3*n*p^2 = 24*((n:ℝ)*C)*(C*p)^2 by ring]
  exact transfer hH hn hq hR hu' hv' hb (rows hn' he)

end C85
