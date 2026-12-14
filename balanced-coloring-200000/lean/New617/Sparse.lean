module
public import New617.Config
@[expose] public section
open Finset Davis617
open scoped Classical
noncomputable section
namespace CaseA.Model
variable {V : Type*} (M : Model V) {T A : Finset V} (u : Setup)

lemma sparse (floor : M.Hereditary) (tiny : M.ρ ≤ eps)
    (clq : M.G.IsClique (T:Set V)) (light : 1-M.mass T ≤ u.a)
    (dis : Disjoint T A) {z b : ℝ} (pos : eps ≤ b) (safe : z+b < 1)
    (test : u.a < (2*b-2*eps)*(1-z-b)) (early : ∀ y ∈ A, M.miss T y ≤ z) :
    M.mass A ≤ (1-M.mass T)/(1-z-b) := by
  have hp : 0 < 1-z-b := by linarith
  have aux (B : Finset V) (sub : B ⊆ A) (ub : M.mass B ≤ 2*b-eps) :
      M.mass B*(1-z-b) ≤ 1-M.mass T := by
    have h := M.influx floor (dis.mono_right sub) (c:=M.mass T-z) (fun y hy => by
      have v := early _ (sub hy); unfold miss at v; linarith only [v])
    rw [M.clique_W clq] at h
    have r := mul_le_mul_of_nonneg_left
      (show 1-z-b ≤ 1-M.mass T+(M.mass T-z)-M.ρ/2-M.mass B/2 by linarith only [ub,tiny])
      (M.mass_nn B)
    have g := floor T
    rw [M.clique_W clq] at g
    have t : M.mass T ≤ 1 := by
      by_contra! h
      linarith only [g,mul_pos (show 0 < 1-M.ρ by linarith [M.small]) (sub_pos.mpr h)]
    linarith only [r,h,mul_nonneg M.pos.le (sub_nonneg.mpr t)]
  apply (le_div_iff₀ hp).mpr
  by_cases low : M.mass A ≤ 2*b-2*eps
  · exact aux A Subset.rfl (by linarith [M.pos])
  obtain ⟨B,s,l,h⟩ := M.slice _ (by linarith only [pos]) (lt_of_not_ge low)
  exact False.elim (by
    linarith only [light,aux B s (by linarith only [h,tiny]),test,
      mul_lt_mul_of_pos_right l hp])

lemma fillBound (nn : 0 ≤ 1-M.mass T) (h : M.mass A ≤ (1-M.mass T)/(1-u.w-u.pad)) :
    M.mass A ≤ (1-M.mass T)*u.P := by
  have hpos : 0 < 1-u.w-u.pad := by linarith only [u.p1,u.p2,u.vp]
  exact h.trans ((div_le_iff₀ hpos).mpr (by
    linarith only [mul_le_mul_of_nonneg_left u.plim nn]))
end CaseA.Model
