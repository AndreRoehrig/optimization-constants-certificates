import C35b.Separation

noncomputable section
namespace C35b.Grid

/-- A coordinate of a launch. Positions are relative to the common launch. -/
structure Flight (D : Grid) (a n : ℕ) where
  X : ℕ → ℝ
  V : ℕ → ℝ
  G : ℕ → ℝ
  flow : D.Flow X V G
  nn : ∀ i, 0 ≤ G i
  zero : X a = 0
  first : V a = 1
  off : G a = 0
  last : V n < 0
  done : G n = 0

structure Table (D : Grid) (a n : ℕ) where
  u : Flight D a n
  v : Flight D a n
  f : ℕ → ℝ
  zero : f a = 0
  support : ∀ i j, a ≤ i → i ≤ n → a ≤ j → j ≤ n →
    f i + u.G i*(u.X j-u.X i) + v.G i*(v.X j-v.X i) +
      2*((u.G i-u.G j)^2+(v.G i-v.G j)^2) ≤ f j

structure Budget (D : Grid) (R : ℕ → ℝ) (A B : ℕ) : Prop where
  mono : Monotone R
  cost : ∀ {a n : ℕ}, A ≤ a → a ≤ n → n ≤ B → ∀ w : Table D a n,
    Real.log ((-w.u.V n-w.v.V n)/2) ≤ R n-R a

namespace Pulse
variable {D : Grid} {μ h : ℝ} {a b i j n A B : ℕ} {R : ℕ → ℝ} {p : D.Pulse μ b}

def flight (r : p.Return) (ha : a ≤ b) (hn : r.n ≤ n) (hh : 0 ≤ h) : Flight D a n where
  X i := (1+h)*p.y i-h*(D.x i-D.x b)+(D.x b-D.x a)
  V i := (1+h)*p.v i-h
  G i := (1+h)*p.g i
  flow := by
    constructor <;> intro i
    · rw [p.flow.kick,g]; ring
    · rw [p.flow.drift]; ring
  nn i := mul_nonneg (by positivity) (p.gn i)
  zero := by rw [(p.init a ha).1]; ring
  first := by rw [(p.init a ha).2]; ring
  off := by simp [g,(p.init a ha).1,max_eq_left (sub_nonpos.mpr (D.inc.monotone ha))]
  last := by
    rw [(p.coast r.after r.endpos hn).1]
    exact sub_neg.mpr (lt_of_lt_of_le (mul_neg_of_pos_of_neg (by positivity)
      (p.down r.after r.endpos)) hh)
  done := by simp [g,max_eq_left (p.coast r.after r.endpos hn).2.2]

theorem hinge_pair (x y : ℝ) :
    max 0 x*(y-x) ≤ max 0 x*(max 0 y-max 0 x) := by
  rcases le_total x 0 with h|h
  · simp [max_eq_left h]
  · rw [max_eq_right h]; exact mul_le_mul_of_nonneg_left (sub_le_sub (le_max_right _ _) le_rfl) h

def scalar (r : p.Return) (hm : μ ≤ 1/4) : Table D b r.n where
  u := flight r le_rfl le_rfl (le_refl 0)
  v := flight r le_rfl le_rfl (le_refl 0)
  f i := μ*(max 0 (p.y i))^2
  zero := by simp [p.initial]
  support := by
    intro i j _ _ _ _
    simp only [flight,g,add_zero,zero_mul,one_mul,sub_zero,sub_self]
    linarith [mul_le_mul_of_nonneg_left (hinge_pair (p.y i) (p.y j)) p.pos.le,
      mul_nonneg (mul_nonneg p.pos.le (sub_nonneg.mpr hm))
        (sq_nonneg (max 0 (p.y i)-max 0 (p.y j)))]

theorem Return.bound (r : p.Return) (hm : μ ≤ 1/4) (K : Budget D R A B)
    (ha : A ≤ b) (hb : r.n ≤ B) : Real.log r.G ≤ R r.n - R b := by
  have hk := K.cost ha r.after.le hb (scalar r hm)
  simp only [scalar,flight] at hk
  rwa [show (-( (1+(0:ℝ))*p.v r.n-0)-((1+(0:ℝ))*p.v r.n-0))/2 = r.G by
    unfold Return.G; ring] at hk

end Pulse
end C35b.Grid
