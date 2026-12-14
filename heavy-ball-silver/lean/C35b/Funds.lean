import C35b.Realize
noncomputable section
namespace C35b
open Grid Finset
open scoped RealInnerProductSpace
variable {S : List Step} {l h d a n t : ℕ} {U : ℝ} {i k j : Fin d}
open Real

theorem expense_le (S : List Step) (l : ℕ) : expense S l S.length ≤ total S := by
  unfold expense total
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk; simp at hk ⊢; omega
  · exact fun _ _ _ => force_pos ..

theorem Attain.pos (M : Attain S l t U) : 0 < U := by
  obtain ⟨i,P,hP⟩ := M
  exact hP.pos

theorem Attain.bound (M : Attain S l t U) (H : Block S l h)
    (ha : l ≤ t) (hb : t < h) (hw : worst S ≤ 1) : U ≤ 4*(1+total S) := by
  obtain ⟨i,P,hP⟩ := M
  have hn := hP.next H ha hb
  have ht : t+1 ≤ S.length := le_trans hb H.len
  have hv : U/2 ≤ P.V S (t+1) i := by
    rw [hn.moving,PiLp.smul_apply,smul_eq_mul,basis_same]
    linarith [mul_le_mul_of_nonneg_right (rate_min S l (t+1)) hP.pos.le]
  have hd : U/2 ≤ P.X S (t+1) i-P.X S t i + (weight S (t+1)-1)*P.V S (t+1) i := by
    rw [P.drift]
    linarith [mul_nonneg (sub_nonneg.mpr (weight_ge S ht)) (P.forward S (t+1))]
  have hz := P.finish ht hP.reached (fun k hk => P.mono S (by omega : k ≤ t))
    (div_nonneg hP.pos.le (by norm_num)) hd
  have he := expense_pos S (t+1) S.length
  have hk := expense_le S (t+1)
  have hj := mul_le_mul_of_nonneg_right hw (show 0 ≤ 1+expense S (t+1) S.length by linarith)
  nlinarith [sq_nonneg (U-4)]

def scores (S : List Step) (l t : ℕ) := {x : ℝ | ∃ U, Attain S l t U ∧ x = 2*log U}

theorem scores_bdd (H : Block S l h) (ha : l ≤ t) (hb : t < h)
    (hw : worst S ≤ 1) : ∀ x ∈ scores S l t, x ≤ 2*log (4*(1+total S)) := by
  rintro x ⟨U,M,rfl⟩
  exact mul_le_mul_of_nonneg_left (log_le_log M.pos (M.bound H ha hb hw)) (by norm_num)

theorem funds (M : Attain S l a U) (H : Block S l h) (ha : l ≤ a) (hb : a < h)
    (hw : worst S ≤ 1) : ∃ R, (grid S l).Budget R a (h-1) ∧
      R (h-1)-R a ≤ 2*log (4*(1+total S))-2*log U := by
  let F (t) := scores S l (max a (min t (h-1)))
  let R (t) := sSup (F t)
  have hn (t) : F t |>.Nonempty := by
    exact ⟨2*log U,U,M.later H ha (le_max_left ..) (by omega),rfl⟩
  have hu (t) : ∀ x ∈ F t, x ≤ 2*log (4*(1+total S)) :=
    scores_bdd H (by omega) (by omega) hw
  have hf (t) : BddAbove (F t) := ⟨_,hu t⟩
  have he (t) (h1 : a ≤ t) (h2 : t ≤ h-1) : F t = scores S l t := by
    unfold F; rw [min_eq_left h2,max_eq_right h1]
  refine ⟨R,⟨?_,?_⟩,?_⟩
  · intro t u htu
    refine csSup_le (hn t) ?_
    rintro _ ⟨V,hV,rfl⟩
    exact le_csSup (hf u) ⟨V,hV.later H (by omega) (by omega) (by omega),rfl⟩
  · intro b e hb' hbe hen T
    have hlt : b < e := by
      rcases hbe.eq_or_lt with hh|hh
      · subst e
        linarith [T.u.first,T.u.last]
      · exact hh
    rw [le_sub_comm]
    refine csSup_le (hn b) ?_
    intro x hx
    rw [he b hb' (by omega)] at hx
    obtain ⟨V,hV,rfl⟩ := hx
    have ha' : 2*log (V*T.Q) ∈ F e := by
      rw [he e (by omega) hen]
      exact ⟨_,hV.transfer H (by omega) (by omega) hlt T,rfl⟩
    have hh : 2*log (V*T.Q) ≤ R e := le_csSup (hf e) ha'
    rw [log_mul hV.pos.ne' T.Qpos.ne'] at hh
    linarith [T.payoff]
  · have h0 : 2*log U ∈ F a := by rw [he _ le_rfl (by omega)]; exact ⟨_,M,rfl⟩
    exact sub_le_sub (csSup_le (hn _) (hu _)) (le_csSup (hf _) h0)
end C35b
