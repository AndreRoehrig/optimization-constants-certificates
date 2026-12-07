import C89d.Descent

namespace C89d
noncomputable section

def six : ℝ := 8280981029 / 250000000000000
def gamma : ℝ := 982563 / 10000
def flagFloor : ℝ := 19779979 / 100000000000
def offDiagonal : ℝ := 19779979 / 9825630000000
def intermediate : ℝ := 108516174651 / 1000000000000000000
def record : ℝ := 42389 / 25000000000000

/-- The rational tangent-line calculation avoids taking a numerical sixth root. -/
theorem seventh_tangent {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) :
    7*u^6*x - 6*u^7 ≤ x^7 := by
  have h : 0 ≤ (x-u)^2*(x^5 + 2*x^4*u + 3*x^3*u^2 + 4*x^2*u^3 + 5*x*u^4 + 6*u^5) := by
    positivity
  linarith only [show (x-u)^2*(x^5 + 2*x^4*u + 3*x^3*u^2 + 4*x^2*u^3 + 5*x*u^4 + 6*u^5) =
    x^7-7*u^6*x+6*u^7 by ring, h]

theorem mix_at {a b t d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h₁ : d ≤ 7*a*t^6 - 6*(a*t^7+b*(1-t)^7))
    (h₂ : d ≤ 7*b*(1-t)^6 - 6*(a*t^7+b*(1-t)^7))
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    d*(p+q)^7 ≤ a*p^7+b*q^7 := by
  let S := p+q
  have hs : 0 ≤ S := add_nonneg hp hq
  have h := add_le_add (mul_le_mul_of_nonneg_left h₁ hp) (mul_le_mul_of_nonneg_left h₂ hq)
  have h' := mul_le_mul_of_nonneg_left h (pow_nonneg hs 6)
  have left := mul_le_mul_of_nonneg_left (seventh_tangent hp (mul_nonneg ht hs)) ha
  have right := mul_le_mul_of_nonneg_left (seventh_tangent hq (mul_nonneg (sub_nonneg.mpr ht') hs)) hb
  calc
    _ = S^6*(p*d+q*d) := by dsimp [S]; ring
    _ ≤ _ := h'
    _ = a*(7*(t*S)^6*p-6*(t*S)^7)+b*(7*((1-t)*S)^6*q-6*((1-t)*S)^7) := by
      dsimp [S]; ring
    _ ≤ _ := add_le_add left right

theorem mix67 (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    intermediate*(p+q)^7 ≤ offDiagonal*p^7 + six*q^7 := by
  apply mix_at (t := 61461738806236/100000000000000) <;>
    first | assumption | norm_num [intermediate, offDiagonal, six]

theorem mix77 (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    record*(p+q)^7 ≤ intermediate*p^7+intermediate*q^7 := by
  apply mix_at (t := 1/2) <;> first | assumption | norm_num [intermediate, record]

variable {V : Type*} [Fintype V]

/-- The two finite flag certificates enter the descent as weighted homogeneous
inequalities. Each represents a statement about real clique counts. -/
def Weighted57 (c : V → V → ℝ) : Prop :=
  ∀ w : V → ℝ, Nonneg w →
    flagFloor * mass w^7 ≤ mass w^2 * clique c 5 w + gamma * clique (opposite c) 7 w

def Pinho66 (c : V → V → ℝ) : Prop :=
  ∀ w : V → ℝ, Nonneg w → six * mass w^6 ≤ clique c 6 w + clique (opposite c) 6 w

theorem from_weighted {c : V → V → ℝ} (hc : Colour c) (h : Weighted57 c) :
    Bound c 5 7 2 0 offDiagonal := by
  intro w hw
  have hred := mul_nonneg (sq_nonneg (mass w)) (clique_nonneg hc 5 hw)
  have hg : 0 < gamma := by norm_num [gamma]
  apply (mul_le_mul_iff_right₀ hg).mp
  have hfg : gamma * offDiagonal = flagFloor := by norm_num [gamma, offDiagonal, flagFloor]
  rw [← mul_assoc, hfg, pow_zero, one_mul, mul_add]
  apply (h w hw).trans
  have hg' : 1 ≤ gamma := by norm_num [gamma]
  linarith only [mul_le_mul_of_nonneg_right hg' hred]

theorem from_six {c : V → V → ℝ} (h : Pinho66 c) : Bound c 6 6 1 1 six := by
  intro w hw
  have h' := mul_le_mul_of_nonneg_left (h w hw) (mass_nonneg hw)
  convert h' using 1 <;> ring

theorem transpose_bound {c : V → V → ℝ} {k l e f : ℕ} {a : ℝ}
    (h : Bound (opposite c) k l e f a) : Bound c l k f e a := by
  intro w hw
  simpa only [opposite_twice, add_comm] using h w hw

/-- For every finite weighted graph, the two flag inequalities imply the
seven-clique bound. Both colours of the off-diagonal certificate are used. -/
theorem seven_of_certificates {c : V → V → ℝ} (hc : Colour c)
    (h57 : Weighted57 c) (h75 : Weighted57 (opposite c)) (h66 : Pinho66 c) :
    Bound c 7 7 0 0 record := by
  have h66' : Pinho66 (opposite c) := fun w hw => by
    simpa only [opposite_twice, add_comm] using h66 w hw
  have h67 : Bound c 6 7 1 0 intermediate :=
    rooted_step hc (from_weighted hc h57) (from_six h66) mix67
  have h76 : Bound c 7 6 0 1 intermediate := transpose_bound
    (rooted_step hc.flip (from_weighted hc.flip h75) (from_six h66') mix67)
  exact rooted_step hc h67 h76 mix77

theorem record_for_unit_mass {c : V → V → ℝ} (hc : Colour c)
    (h57 : Weighted57 c) (h75 : Weighted57 (opposite c)) (h66 : Pinho66 c)
    (w : V → ℝ) (hw : Nonneg w) (hm : mass w = 1) :
    42389 / 25000000000000 ≤ clique c 7 w + clique (opposite c) 7 w := by
  simpa only [hm, one_pow, mul_one, one_mul, record] using seven_of_certificates hc h57 h75 h66 w hw

end
end C89d
