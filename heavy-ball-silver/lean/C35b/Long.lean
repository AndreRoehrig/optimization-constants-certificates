import C35b.Quiet
noncomputable section
namespace C35b.Grid.Quiet
open Finset
variable {D : Grid} {a A B N i j u : ℕ} {R : ℕ → ℝ} (Q : Quiet D R A B N u)
include Q

theorem long : N/5 < D.dur N u := by
  by_contra! he
  obtain ⟨r,hr,_⟩ := Q.launch he le_rfl (Nat.le_add_right ..)
  have hp := Q.slow r
  rw [hr] at hp
  obtain ⟨a,s,ha,_,ha₀,ha₁,h1,h2,hs,_⟩ := Q.choose he hp (le_refl 40) (by norm_num)
  obtain ⟨b,t,hb,hb',hb₀,hb₁,h3,h4,ht,hn⟩ := Q.choose he hp (by norm_num) (le_refl 45)
  have H : Pulse.Phase r s t (D.dur N u) :=
    ⟨hp,by linarith,h1,h2,h3,h4,ha₀,by norm_num at ha₁; exact ha₁,hb₀,
      by norm_num at hb₁; exact hb₁⟩
  have hv := H.benefit spring_le Q.K (Q.left.trans ha) (by have := Q.right; omega) hs ht
  have hq := Q.change ha (by omega : t.n ≤ u+2*N)
  unfold tolerance at hq
  linarith [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (Q.K.mono (H.later.trans t.after).le)),
    lift_pos]

theorem clear (hi : u < i) (hb : 5*i ≤ 5*u+N) : 0 < (D.wave u).y i := by
  by_contra! hn
  obtain ⟨r⟩ := (D.wave u).result ⟨i,hi,hn⟩
  have he : r.n ≤ i := not_lt.mp fun h => hn.not_gt (r.before i hi h)
  have hx := Q.long
  rw [cut r,min_def] at hx
  have hu : (N:ℝ)/5 < r.len := by split at hx <;> linarith
  unfold Pulse.Return.len at hu
  have hh : 5*(i:ℝ) ≤ 5*u+N := by exact_mod_cast hb
  linarith [D.upper hi.le,r.upper,D.inc.monotone he]
end C35b.Grid.Quiet
