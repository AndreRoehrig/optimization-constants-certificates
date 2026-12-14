import C35b.Tilt
noncomputable section
namespace C35b.Grid
open Real
theorem log_floor {x z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (h : 1+z ≤ x) :
    z/2 ≤ log x := by
  have hx : 0 < 1+z := by positivity
  apply le_trans _ (log_le_log hx h)
  have hh := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at hh
  have hi : (1+z)⁻¹ ≤ 1-z/2 := by
    rw [inv_le_iff_one_le_mul₀ hx]; nlinarith
  linarith

def tolerance := liftSize/100000
theorem tol_pos : 0 < tolerance := div_pos lift_pos (by norm_num)
theorem tol_small : tolerance ≤ 1/1000000 := by unfold tolerance; linarith [lift_small]

variable {D : Grid} {μ P : ℝ} {a b i j u A B : ℕ} {R : ℕ → ℝ}
variable {z : D.Pulse μ u} {p : D.Pulse μ a} {q : D.Pulse μ b}
  {r : z.Return} {s : p.Return} {t : q.Return}

theorem Pulse.Phase.benefit (H : Pulse.Phase r s t P) (hm : μ ≤ 1/8)
    (K : Budget D R A B) (ha : A ≤ a) (hn : t.n ≤ B)
    (hs : liftSize/10 ≥ P*(1-s.G)) (ht : liftSize/10 ≥ P*(1-t.G)) :
    liftSize/10 ≤ P*(R t.n - R a) := by
  have hP := H.big
  have hp : 0 < P := by linarith
  have hV := K.cost ha (H.later.trans t.after).le hn (H.tilted hm)
  have hw : s.n ≤ t.n := by
    obtain ⟨s',hs'⟩ := Pulse.earlier p t H.later
    rwa [s'.uniq s] at hs'
  simp only [Pulse.Phase.tilted,Pulse.flight, (p.coast s.after s.endpos hw).1] at hV
  let d := liftSize/P
  have hd : 0 < d := div_pos lift_pos hp
  have hq : P*d = liftSize := mul_div_cancel₀ _ hp.ne'
  have hu : 1+d/5 ≤ (-((1+d)*p.v s.n-d)-((1+0)*q.v t.n-0))/2 := by
    apply le_of_mul_le_mul_left _ hp
    have hh := mul_nonneg (mul_nonneg hp.le hd.le) s.speed.le
    unfold Pulse.Return.G at hs ht hh
    linarith [lift_pos]
  have hv : d/5 ≤ 1 := by
    have hi : liftSize/P ≤ 1 := (div_le_iff₀ hp).mpr (by linarith [lift_small])
    unfold d; linarith
  linarith [mul_le_mul_of_nonneg_left ((log_floor (by positivity) hv hu).trans hV) hp.le]

def spring : ℝ := 1/1000000000000
theorem spring_pos : 0 < spring := by norm_num [spring]
theorem spring_le : spring ≤ 1/8 := by norm_num [spring]
def wave (D : Grid) (a : ℕ) := D.pulse spring a spring_pos

theorem Budget.large (K : Budget D R A B) (ha : A ≤ a) (hb : a+2 ≤ B)
    (hm : 64 ≤ D.m (a+1)) : 1/2 ≤ R (a+2)-R a := by
  let y := D.pulse (1/4) a (by norm_num)
  have h1 : y.y (a+1) = D.x (a+1)-D.x a := by
    rw [y.flow.drift,y.free,y.initial,zero_add,mul_one]
  have h2 : y.v (a+2) ≤ -7 := by
    rw [y.flow.kick,y.free,h1,max_eq_right (D.gap a).le]
    linarith [mul_le_mul hm (D.lo a) (by norm_num) (D.nn _)]
  have h3 : y.y (a+2) ≤ 0 := by
    rw [y.flow.drift,h1]; linarith [D.hi a,mul_le_mul_of_nonneg_left h2 (D.gap (a+1)).le,D.lo (a+1)]
  let r : y.Return := ⟨a+2,by omega,fun i hi hi' => by
    rw [show i = a+1 by omega,h1]; exact D.gap a,h3⟩
  have hh : 1+1 ≤ r.G := by change 1+1 ≤ -y.v (a+2); linarith
  exact (log_floor zero_le_one le_rfl hh).trans (r.bound le_rfl K ha hb)

end C35b.Grid
