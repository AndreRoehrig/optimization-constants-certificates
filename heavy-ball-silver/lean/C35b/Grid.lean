import C35b.Bending
noncomputable section
namespace C35b
structure Grid where
  x : ℕ → ℝ
  m : ℕ → ℝ
  lo : ∀ i, 1/2 ≤ x (i+1) - x i
  hi : ∀ i, x (i+1) - x i ≤ 1
  nn : ∀ i, 0 ≤ m i

namespace Grid
variable (D : Grid) {i j a b : ℕ}

theorem gap (i) : 0 < D.x (i+1) - D.x i := lt_of_lt_of_le (by norm_num) (D.lo _)

theorem inc : StrictMono D.x := strictMono_nat_of_lt_succ fun i => sub_pos.mp (D.gap i)
theorem lower (h : i ≤ j) : ((j:ℝ)-i)/2 ≤ D.x j - D.x i := by
  induction j,h using Nat.le_induction with
  | base => simp
  | succ j _ ih => push_cast; linarith [D.lo j]
theorem upper (h : i ≤ j) : D.x j - D.x i ≤ (j:ℝ)-i := by
  induction j,h using Nat.le_induction with
  | base => simp
  | succ j _ ih => push_cast; linarith [D.hi j]
theorem sep (h : i < j) : 1/2 ≤ D.x j - D.x i :=
  (D.lo i).trans (sub_le_sub (D.inc.monotone (show i+1 ≤ j from h)) le_rfl)

theorem beyond (a : ℕ) (c : ℝ) : ∃ j > a, c < D.x j := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(c-D.x a))
  refine ⟨a+n+1,by omega,?_⟩
  have h := D.lower (show a ≤ a+n+1 by omega)
  push_cast at h; linarith

/-- The incoming velocity is recorded at each node. -/
structure Flow (y v f : ℕ → ℝ) : Prop where
  kick : ∀ i, v (i+1) = v i - D.m i * f i
  drift : ∀ i, y (i+1) = y i + (D.x (i+1)-D.x i)*v (i+1)

variable {D} {y v f : ℕ → ℝ}
namespace Flow
theorem dec (h : D.Flow y v f) (hf : ∀ i, 0 ≤ f i) : Antitone v := by
  apply antitone_nat_of_succ_le
  intro i
  rw [h.kick]
  exact sub_le_self _ (mul_nonneg (D.nn i) (hf i))

theorem chord (h : D.Flow y v f) (hf : ∀ i, 0 ≤ f i) (hij : i ≤ j) :
    (D.x j-D.x i)*v j ≤ y j-y i ∧ y j-y i ≤ (D.x j-D.x i)*v (i+1) := by
  induction j,hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hd := h.dec hf
    rw [h.drift]
    exact ⟨by linarith [ih.1,mul_le_mul_of_nonneg_left (hd (Nat.le_succ j))
                   (sub_nonneg.mpr (D.inc.monotone hj))],
             by linarith [ih.2,mul_le_mul_of_nonneg_left (hd (Nat.succ_le_succ hj)) (D.gap j).le]⟩

theorem tangent (h : D.Flow y v f) (hf : ∀ i, 0 ≤ f i) (i j) :
    y j ≤ y i + (D.x j-D.x i)*v i := by
  rcases le_total i j with hh|hh
  · linarith [(h.chord hf hh).2,mul_le_mul_of_nonneg_left
      (h.dec hf (Nat.le_succ i)) (sub_nonneg.mpr (D.inc.monotone hh))]
  · linarith [(h.chord hf hh).1]

theorem right (h : D.Flow y v f) (hf : ∀ i, 0 ≤ f i) (i j) :
    y j ≤ y i + (D.x j-D.x i)*v (i+1) := by
  have := h.tangent hf (i+1) j
  rw [h.drift i] at this; linarith

theorem chord_ge (h : D.Flow y v f) (hf : ∀ i, 0 ≤ f i) {k : ℕ} (hi : i ≤ j) (hk : j ≤ k) :
    min (y i) (y k) ≤ y j := by
  rcases le_total (v j) 0 with hv|hv
  · apply (min_le_right _ _).trans
    linarith [h.tangent hf j k,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (D.inc.monotone hk)) hv]
  · apply (min_le_left _ _).trans
    linarith [(h.chord hf hi).1,mul_nonneg (sub_nonneg.mpr (D.inc.monotone hi)) hv]
end Flow

structure Pulse (D : Grid) (μ : ℝ) (a : ℕ) where
  y : ℕ → ℝ
  v : ℕ → ℝ
  pos : 0 < μ
  flow : D.Flow y v (fun i => μ * max 0 (y i))
  init : ∀ i, i ≤ a → y i = D.x i-D.x a ∧ v i = 1

variable (D) (μ : ℝ) (a : ℕ)
def shoot : ℕ → ℝ × ℝ
  | 0 => (D.x 0-D.x a,1)
  | i+1 =>
    let p := shoot i
    let w := p.2 - D.m i * (μ * max 0 p.1)
    (p.1 + (D.x (i+1)-D.x i)*w,w)

def pulse (hμ : 0 < μ) : D.Pulse μ a where
  y i := (D.shoot μ a i).1
  v i := (D.shoot μ a i).2
  pos := hμ
  flow := by constructor <;> intro i <;> rw [shoot]
  init := by
    intro i hi
    induction i with
    | zero => simp [shoot]
    | succ i ih =>
      obtain ⟨h,v⟩ := ih (by omega)
      have hn := sub_nonpos.mpr (D.inc.monotone (show i ≤ a by omega))
      simp [shoot, h,v,max_eq_left hn]

end Grid
end C35b
