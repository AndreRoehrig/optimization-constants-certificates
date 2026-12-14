import C35b.Long
noncomputable section
namespace C35b.Grid
open Finset

def mass (D : Grid) (i j : ℕ) := ∑ k ∈ Ico i j, min 1 (D.m k)
def pad := 1000000000000000
def span (L : ℕ) := 16*pad*L

variable {D : Grid} {A B N i j u w L : ℕ} {R : ℕ → ℝ}

theorem room {p : D.Pulse spring u} (hl : 0 < L) (hi : u < i) (_hw : j < w)
    (hij : i ≤ j) (hpos : 0 < p.y i) (hpos' : 0 < p.y j) (hpos'' : 0 < p.y w)
    (ha : 100000000000000*L ≤ D.x i-D.x u)
    (hb : 100000000000000*L ≤ D.x w-D.x j)
    (hc : D.x j-D.x i ≤ L) :
    2*L*(p.v i-p.v j) ≤ spring*min (p.y i) (p.y j) := by
  have hh : 100000000000000*L*p.v i ≤ p.y i := by
    rcases le_total (p.v i) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans hpos.le
    · linarith [(p.flow.chord p.gn hi.le).1,p.initial,mul_le_mul_of_nonneg_right ha h]
  have ht : -(100000000000000*L*p.v j) ≤ p.y j := by
    rcases le_total (p.v j) 0 with h|h
    · linarith [p.flow.tangent p.gn j w,mul_le_mul_of_nonpos_right hb h]
    · linarith [mul_nonneg (show 0 ≤ 100000000000000*(L:ℝ) by positivity) h]
  have hv : 100*(p.y j-p.y i) ≤ p.y i := by
    rcases le_total (p.v i) 0 with h|h
    · linarith [p.flow.tangent p.gn i j,
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (D.inc.monotone hij)) h]
    · linarith [p.flow.tangent p.gn i j,mul_le_mul_of_nonneg_right hc h]
  have hu : 100*(p.y i-p.y j) ≤ p.y j := by
    rcases le_total (p.v j) 0 with h|h
    · linarith [p.flow.tangent p.gn j i,mul_le_mul_of_nonpos_right hc h]
    · linarith [p.flow.tangent p.gn j i,
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (D.inc.monotone hij)) h]
  unfold spring
  rw [min_def]
  split <;> linarith

theorem telescope (f : ℕ → ℝ) (h : i ≤ j) :
    ∑ k ∈ Ico i j, (f k-f (k+1)) = f i-f j := by
  induction j,h using Nat.le_induction with
  | base => simp
  | succ j hj ih => rw [sum_Ico_succ_top hj,ih]; ring

theorem sparse (Q : Quiet D R A B (span L) u) (hl : 0 < L) :
    L*D.mass (u+pad*L) (u+pad*L+L) ≤ 1 := by
  let i := u+pad*L
  let j := i+L
  let w := j+pad*L
  let p := D.wave u
  have hi : u < i := by unfold i pad; omega
  have hw : j < w := by unfold w pad; omega
  have hij : i ≤ j := by unfold j; omega
  have h0 : 5*w ≤ 5*u+span L := by unfold w j i span pad; omega
  have h1 : 0 < p.y i := Q.clear hi (by omega)
  have h2 : 0 < p.y j := Q.clear (by omega) (by omega)
  have h3 : 0 < p.y w := Q.clear (by omega) h0
  have ha : 100000000000000*L ≤ D.x i-D.x u := by
    have hh := D.lower hi.le
    unfold i pad at hh ⊢; push_cast at hh; linarith [Nat.cast_nonneg (α := ℝ) L]
  have hb : 100000000000000*L ≤ D.x w-D.x j := by
    have hh := D.lower hw.le
    unfold w pad at hh ⊢; push_cast at hh; linarith [Nat.cast_nonneg (α := ℝ) L]
  have hc : D.x j-D.x i ≤ L := by
    have hh := D.upper hij
    unfold j at hh ⊢; push_cast at hh; linarith
  have hr := room hl hi hw hij h1 h2 h3 ha hb hc
  let Y := spring * min (p.y i) (p.y j)
  have hy : 0 < Y := mul_pos spring_pos (lt_min h1 h2)
  have hf : D.mass i j * Y ≤ p.v i-p.v j := by
    unfold mass; rw [sum_mul]
    rw [← telescope p.v hij]
    apply sum_le_sum
    intro k hk
    obtain ⟨hik,hkj⟩ := mem_Ico.mp hk
    rw [p.flow.kick,sub_sub_cancel]
    exact mul_le_mul (min_le_right _ _) (mul_le_mul_of_nonneg_left
      ((p.flow.chord_ge p.gn hik hkj.le).trans (le_max_right _ _)) spring_pos.le) hy.le (D.nn k)
  change (L:ℝ)*D.mass i j ≤ 1
  apply le_of_mul_le_mul_right _ hy
  change 2*L*(p.v i-p.v j) ≤ Y at hr
  linarith [mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg L)]

end C35b.Grid
