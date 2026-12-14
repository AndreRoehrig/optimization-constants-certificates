import C35b.Motion
import C35b.Turn
noncomputable section
namespace C35b
open Finset

variable {S : List Step} {l t : ℕ} {f u v : ℕ → ℝ}
theorem Motion.fall (h : Motion S l f u v) (hf : ∀ i, 0 ≤ f i) (ht : l ≤ t)
    (hv : v t ≤ 0) : v (t+1) ≤ 0 := by
  rw [h.kick t ht]
  exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (beta_pos S _) hv).trans
    (mul_nonneg (eta_pos S _) (hf t)))

theorem Motion.unimodal (h : Motion S l f u v) (hf : ∀ i, 0 ≤ f i)
    {j : ℕ} (hj : l ≤ j) (ht : j ≤ t) : u l ≤ u j ∨ u t ≤ u j := by
  by_cases h0 : u l ≤ u j
  · exact Or.inl h0
  have hv : v j ≤ 0 := by
    clear ht
    induction j,hj using Nat.le_induction with
    | base => exact False.elim (h0 le_rfl)
    | succ j hj ih =>
      by_cases hn : u l ≤ u j
      · rw [h.drift j hj] at h0; linarith
      exact h.fall hf hj (ih hn)
  right
  suffices u t ≤ u j ∧ v t ≤ 0 from this.1
  induction t,ht using Nat.le_induction with
  | base => exact ⟨le_rfl,hv⟩
  | succ t ht ih =>
    have hn := h.fall hf (hj.trans ht) ih.2
    rw [h.drift t (hj.trans ht)]
    exact ⟨(add_le_of_nonpos_right hn).trans ih.1, hn⟩

namespace Bend
variable {e a : ℝ}
abbrev State := (ℝ × ℝ) × (ℝ × ℝ)
def start (l : ℕ) (e a : ℝ) (z : ℝ × ℝ) : State :=
  (((1-a)*z.1-z.2/e,z.2),(if l=0 then 0 else z.1,0))

def push (S : List Step) (he : Small e) (i : ℕ) (s : State) : State :=
  let d := project he s.1.1 s.1.2
  let U := beta S i * s.2.1 - eta S i * (d.1/2)
  let W := beta S i * s.2.2 - eta S i * (d.2/2)
  ((s.1.1+U,s.1.2+W),(U,W))

def orbit (S : List Step) (he : Small e) (l : ℕ) (a : ℝ) (z : ℝ × ℝ) : ℕ → State
  | 0 => start l e a z
  | t+1 => if t < l then start l e a z else push S he (t+1) (orbit S he l a z t)

theorem orbit_init (S : List Step) (he : Small e) (l : ℕ) (a : ℝ) (z : ℝ × ℝ) :
    orbit S he l a z l = start l e a z := by
  cases l with
  | zero => rfl
  | succ k => rw [orbit,ite_eq_left (Nat.lt_succ_self _)]

theorem orbit_step (S : List Step) (he : Small e) (a : ℝ) (z : ℝ × ℝ) (ht : l ≤ t) :
    orbit S he l a z (t+1) = push S he (t+1) (orbit S he l a z t) := by
  rw [orbit,ite_eq_right (not_lt.mpr ht)]

theorem orbit_cont (S : List Step) (he : Small e) (l : ℕ) (a : ℝ) (t : ℕ) :
    Continuous (fun z => orbit S he l a z t) := by
  have hs : Continuous (start l e a) := by unfold start; split <;> fun_prop
  induction t with
  | zero => exact hs
  | succ t ih =>
    by_cases ht : t < l
    · simp only [orbit,ite_eq_left ht]; exact hs
    simp only [orbit,ite_eq_right ht]
    have hp : Continuous (push S he (t+1)) := by
      let d := fun s : State => project he s.1.1 s.1.2
      have hd : Continuous d := (continuous_project he).comp continuous_fst
      unfold push
      change Continuous (fun s : State => ((s.1.1+(beta S (t+1)*s.2.1-eta S (t+1)*((d s).1/2)),
        s.1.2+(beta S (t+1)*s.2.2-eta S (t+1)*((d s).2/2))),
        (beta S (t+1)*s.2.1-eta S (t+1)*((d s).1/2),beta S (t+1)*s.2.2-eta S (t+1)*((d s).2/2))))
      fun_prop
    exact hp.comp ih

structure Arc (S : List Step) (l : ℕ) (e a U W : ℝ) where
  u : ℕ → ℝ
  w : ℕ → ℝ
  v : ℕ → ℝ
  z : ℕ → ℝ
  p : ℕ → ℝ
  q : ℕ → ℝ
  opt : ∀ t, Best e (u t) (w t) (p t) (q t)
  h₁ : Motion S l (fun i => p i / 2) u v
  h₂ : Motion S l (fun i => q i / 2) w z
  hu : u l = (1-a)*U-W/e
  hw : w l = W
  hv : v l = if l=0 then 0 else U
  hz : z l = 0

def getArc (S : List Step) (he : Small e) (l : ℕ) (a : ℝ) (X : ℝ × ℝ) : Arc S l e a X.1 X.2 :=
  let s := orbit S he l a X
  { u := fun t => (s t).1.1
    w := fun t => (s t).1.2
    v := fun t => (s t).2.1
    z := fun t => (s t).2.2
    p := fun t => (project he (s t).1.1 (s t).1.2).1
    q := fun t => (project he (s t).1.1 (s t).1.2).2
    opt := fun _ => projected _ _ _
    h₁ := ⟨fun t ht => by dsimp only [s]; rw [orbit_step _ _ _ _ ht]; rfl,
      fun t ht => by dsimp only [s]; rw [orbit_step _ _ _ _ ht]; rfl⟩
    h₂ := ⟨fun t ht => by dsimp only [s]; rw [orbit_step _ _ _ _ ht]; rfl,
      fun t ht => by dsimp only [s]; rw [orbit_step _ _ _ _ ht]; rfl⟩
    hu := by dsimp only [s]; rw [orbit_init]; rfl
    hw := by dsimp only [s]; rw [orbit_init]; rfl
    hv := by dsimp only [s]; rw [orbit_init]; rfl
    hz := by dsimp only [s]; rw [orbit_init]; rfl }

namespace Arc
variable {U W : ℝ} (b : Arc S l e a U W)
theorem wu (ht : l ≤ t) :
    b.u t = (reach S l t - a)*U - W/e - ∑ i ∈ Ioc l t, loadW S t i * (b.p (i-1)/2) := by
  rw [b.h₁.pos ht,b.hu,b.hv,reach]; split <;> ring

theorem ww (ht : l ≤ t) :
    b.w t = W - ∑ i ∈ Ioc l t, loadW S t i * (b.q (i-1)/2) := by
  rw [b.h₂.pos ht,b.hw,b.hz]; ring

theorem inner_min {A : ℝ} (h0 : A ≤ b.u l) (h1 : A ≤ b.u t) {i : ℕ} (hi : l ≤ i) (ht : i ≤ t) :
    A ≤ b.u i := by
  have hh := b.h₁.unimodal (fun i => div_nonneg (b.opt i).p0 (by norm_num)) hi ht
  exact hh.elim h0.trans h1.trans

theorem high (he : Small e) (ht : l ≤ t) :
    b.w t ≤ W ∧ W - charge S l t / 2 ≤ b.w t ∧
      b.u t ≤ (reach S l t - a)*U - W/e ∧
      (reach S l t - a)*U - W/e - (1+e)*charge S l t / 2 ≤ b.u t := by
  have bounds (f : ℕ → ℝ) (C : ℝ) (h : ∀ i, 0 ≤ f i ∧ f i ≤ C) :
      0 ≤ ∑ i ∈ Ioc l t, loadW S t i * (f (i-1)/2) ∧
      (∑ i ∈ Ioc l t, loadW S t i * (f (i-1)/2)) ≤ C * charge S l t / 2 := by
    refine ⟨sum_nonneg fun i _ => mul_nonneg (loadW_pos S t i) (div_nonneg (h _).1 (by norm_num)),?_⟩
    unfold charge
    rw [mul_sum,Finset.sum_div]
    refine sum_le_sum fun i _ => ?_
    linarith [mul_le_mul_of_nonneg_left (h (i-1)).2 (loadW_pos S t i)]
  obtain ⟨h1,h2⟩ := bounds b.p (1+e) (fun i => ⟨(b.opt i).p0,(b.opt i).toAllowed.pmax he⟩)
  obtain ⟨h3,h4⟩ := bounds b.q 1 (fun i => ⟨(b.opt i).q0,(b.opt i).toAllowed.qmax he⟩)
  rw [b.wu ht,b.ww ht]
  refine ⟨by linarith,by linarith,by linarith,by linarith⟩
end Arc
end C35b.Bend
