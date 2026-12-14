import C35b.Problem

/- Realize the silver operator as a predetermined list for every horizon. -/
noncomputable section
namespace C35b
open Set Filter HeavyBallPEP.RecursiveGluing

theorem rho_gt_two : 2 < silverRho := by
  have hs : (1:ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold silverRho
  linarith

theorem silver_pos : 0 < silver := by
  apply div_pos
  · apply Real.log_pos
    change 1 < silverRho
    linarith [rho_gt_two]
  · exact Real.log_pos (by norm_num)

theorem two_silver : (2:ℝ)^silver = silverRho := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold silver
  rw [mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne', Real.exp_log]
  · rfl
  · positivity

def bridge (k : ℕ) : Step :=
  gd (sJoinStep (1/silverRho^k)) (by
    have h : 0 ≤ Real.sqrt 2 - 1 := by
      have := rho_gt_two
      unfold silverRho at this
      linarith
    have hp := silverRho_pos
    unfold sJoinStep
    positivity)

def tree : ℕ → List Step
  | 0 => []
  | k+1 => tree k ++ bridge k :: tree k

theorem tree_length (k : ℕ) : (tree k).length + 1 = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [tree, List.length_append, List.length_cons, pow_succ]
    omega

theorem tree_run {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → E) (x v : E) (k : ℕ) :
    (run (tree k) g x v).1 = iteratedSJoin g id 1 k x := by
  induction k generalizing x v with
  | zero => rfl
  | succ k ih =>
    rw [tree, run_append, bridge, run_gd, ih, ih]
    rfl

theorem tree_worst (k : ℕ) (hk : 1 ≤ k) (m : ℕ) :
    worst (tree k ++ List.replicate m idle) ≤ 1/silverRho^k := by
  have hp := silverRho_pos
  have hpow : 2 < silverRho^k :=
    rho_gt_two.trans_le (le_self_pow₀ (by linarith [rho_gt_two]) (by omega))
  have hη : 1/silverRho^k ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hpow.le
  refine ciSup_le (fun P => ?_)
  unfold gap
  rw [run_append, run_idle, tree_run]
  have hc := univ_s_composable_iterated P.sm.defect (id_univ_s_composable P.f P.g)
    zero_lt_one k
  have hb := univ_s_composable_obj_bound hc (by positivity) (by linarith) P.x₀ P.z
    (P.sm.stationary P.z P.minimum)
  refine hb.trans ((mul_le_of_le_one_right (by
      apply div_nonneg (by positivity)
      linarith) (by nlinarith [P.start, norm_nonneg (P.x₀-P.z)])).trans ?_)
  exact div_le_self (by positivity) (by linarith)

theorem silver_error {T : ℕ} (h : 1 ≤ T) : error T ≤ silverRho / (T:ℝ)^silver := by
  let k := Nat.log 2 (T+1)
  have hk : 1 ≤ k := Nat.log_pos (by norm_num) (by omega)
  have hT : 2^k ≤ T+1 := Nat.pow_log_le_self 2 (by omega)
  have ht : (tree k ++ List.replicate (T-(tree k).length) idle).length = T := by
    simp only [List.length_append, List.length_replicate]
    have := tree_length k
    omega
  refine (error_le_worst _ ht).trans ((tree_worst k hk _).trans ?_)
  have hgt : 0 < (T:ℝ) := by exact_mod_cast h
  have he : (T:ℝ) ≤ (2:ℝ)^k.succ := by
    have he' : T ≤ 2^k.succ := le_trans (Nat.le_succ T)
      (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (T+1)).le
    exact_mod_cast he'
  have hρ := silverRho_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hs := Real.rpow_le_rpow hgt.le he silver_pos.le
  rwa [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), two_silver, pow_succ'] at hs

end C35b
