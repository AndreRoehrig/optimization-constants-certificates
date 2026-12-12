module

public import C100a.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

namespace C100a

/-- Analytic properties needed of the angular average. -/
structure Wave where
  J : ℝ → ℝ
  D : ℝ → ℝ
  DD : ℝ → ℝ
  hj : ∀ x, HasDerivAt J (D x) x
  hd : ∀ x, HasDerivAt D (DD x) x
  ode : ∀ x, 0 < x → DD x + J x + D x / x = 0
  atZero : J 0 = 1
  flat : D 0 = 0
  slope : ∀ x, |D x| ≤ 1
  curve : ∀ x, |DD x| ≤ 1

noncomputable section
theorem rise {f g : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Set.Ioo a b, g x ≤ C) : f b - f a ≤ C * (b-a) := by
  rcases hab.eq_or_lt with h|h
  · subst b; simp
  obtain ⟨x,hx,hg'⟩ := exists_hasDerivAt_eq_slope f g h hc hd
  exact (div_le_iff₀ (sub_pos.mpr h)).mp (hg' ▸ hg x hx : (f b - f a)/(b-a) ≤ C)

namespace Jet

def loss (W : Wave) (n : Nat) (p : Coefs) (t : ℝ) :=
  (W.J (n+t) - approx p t)^2 + (W.D (n+t) - approx (diff p) t)^2

def rate (W : Wave) (n : Nat) (p : Coefs) (t : ℝ) :=
  2*(W.D (n+t) - approx (diff p) t)*
   (W.J (n+t) - approx p t + (W.DD (n+t) - approx (diff (diff p)) t))

theorem loss_deriv (W : Wave) (n : Nat) (p : Coefs) (t : ℝ) :
    HasDerivAt (loss W n p) (rate W n p t) t := by
  have hx : HasDerivAt (fun x : ℝ => (n:ℝ)+x) 1 t := (hasDerivAt_id' t).const_add _
  have hj := ((W.hj _).comp t hx).sub (approx_deriv p t)
  have hd := ((W.hd _).comp t hx).sub (approx_deriv (diff p) t)
  convert (hj.pow 2).add (hd.pow 2) using 1
  · ext x; rfl
  · simp [rate, Function.comp_def]; ring

theorem rate_bound (W : Wave) {n : Nat} {p : Coefs} (hp : validPiece n p = true)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) : rate W n p t ≤ 1/10^24 := by
  let v := W.D (n+t) - approx (diff p) t
  let r := approx (diff (diff p)) t + approx p t + approx (diff p) t / (n+t)
  have hr : |r| ≤ 1/10^25 := residual_bound hp ht
  have hv : |v| ≤ 4 := by
    have hb := deriv_bound hp (show |t| ≤ 1 by rw [abs_of_pos ht.1]; exact ht.2.le)
    exact (abs_sub _ _).trans ((add_le_add (W.slope _) hb).trans (by norm_num))
  have hn : 0 < (n:ℝ)+t := add_pos_of_nonneg_of_pos (by positivity) ht.1
  have hode := W.ode _ hn
  have eq : rate W n p t = -(2*v*r) - 2*v^2/(n+t) := by
    unfold rate
    rw [show W.DD (n+t) = -W.J (n+t) - W.D (n+t) / (n+t) by linarith only [hode]]
    unfold v r
    ring
  rw [eq]
  have hu : |2*v*r| ≤ 1/10^24 := by
    rw [abs_mul, abs_mul, abs_of_pos (show (0:ℝ)<2 by norm_num)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2)) hr
      (abs_nonneg _) (by norm_num)).trans ?_
    norm_num
  exact (sub_le_self _ (by positivity)).trans ((neg_le_abs _).trans hu)

theorem one_step (W : Wave) {n : Nat} {p : Coefs} (hp : validPiece n p = true)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    loss W n p t ≤ loss W n p 0 + 1/10^24 := by
  have h := rise (f:=loss W n p) (g:=rate W n p) (C:=1/10^24) ht.1
    (fun x _ => (loss_deriv W n p x).continuousAt.continuousWithinAt)
    (fun x _ => loss_deriv W n p x) (fun _ hx => rate_bound W hp ⟨hx.1, hx.2.trans_le ht.2⟩)
  linarith [ht.2]

variable {tbl : Table}

theorem table_spec (h : validate tbl = true) (i : Nat) (hi : i < tbl.size) :
    connected tbl i = true ∧ validPiece i (piece tbl i) = true := by
  simp only [validate,Bool.and_eq_true,List.all_eq_true] at h
  exact h.2 i (List.mem_range.mpr hi)

theorem loss_at (W : Wave) (h : validate tbl = true) (n : Nat) (hn : n < tbl.size)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    loss W n (piece tbl n) t ≤ (n+1:ℝ)/10^24 := by
  induction n generalizing t with
  | zero =>
    obtain ⟨hc,hp⟩ := table_spec h 0 hn
    simp only [connected, Bool.and_eq_true, beq_iff_eq] at hc
    have h0 : loss W 0 (piece tbl 0) 0 = 0 := by
      simp [loss, approx, W.atZero, W.flat, hc.1, hc.2, factor_pos.ne']
    have hh := one_step W hp ht
    rw [h0] at hh
    simpa using hh
  | succ n ih =>
    obtain ⟨hc,hp⟩ := table_spec h (n+1) hn
    simp only [connected, Bool.and_eq_true, beq_iff_eq] at hc
    have hx : loss W (n+1) (piece tbl (n+1)) 0 = loss W n (piece tbl n) 1 := by
      simp only [loss, approx, Nat.cast_add, Nat.cast_one, add_zero, eval_zero,
        eval_one, hc.1, hc.2]
    have prev := ih (by omega) 1 ⟨by norm_num,le_rfl⟩
    have hh := one_step W hp ht
    rw [hx] at hh
    push_cast
    linarith

theorem approx_error (W : Wave) (h : validate tbl = true) (size : tbl.size ≤ 40000)
    (n : Nat) (hn : n < tbl.size) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |W.J (n+t) - approx (piece tbl n) t| ≤ (1:ℝ)/10^9 ∧
    |W.D (n+t) - approx (diff (piece tbl n)) t| ≤ (1:ℝ)/10^9 := by
  have h1 : (n:ℝ)+1 ≤ 40000 := by exact_mod_cast (show n+1 ≤ 40000 by omega)
  have h2 := loss_at W h n hn t ht
  unfold loss at h2
  change (_)^2 + (_)^2 ≤ _ at h2
  constructor
  · rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num),sq_abs]
    nlinarith [sq_nonneg (W.D (n+t) - approx (diff (piece tbl n)) t)]
  · rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num),sq_abs]
    nlinarith [sq_nonneg (W.J (n+t) - approx (piece tbl n) t)]

end Jet
end
end C100a
