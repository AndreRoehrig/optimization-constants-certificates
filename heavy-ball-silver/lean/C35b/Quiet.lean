import C35b.Potential
noncomputable section
namespace C35b.Grid.Quiet
open Finset
variable {D : Grid} {a A B N i j u : ℕ} {R : ℕ → ℝ} (Q : Quiet D R A B N u)
include Q

theorem size : (1000000:ℝ) ≤ N := by exact_mod_cast Q.large

theorem small (hi : u < i) (hj : i ≤ u+N) : D.m i ≤ 64 := by
  by_contra! hm
  cases i with
  | zero => omega
  | succ i =>
    have hh := Q.K.large (by have := Q.left; omega : A ≤ i) (by have := Q.right; omega) hm.le
    have h := Q.change (by omega : u ≤ i) (by have := Q.large; omega : i+2 ≤ u+2*N)
    linarith [le_mul_of_one_le_left (show 0 ≤ R (i+2)-R i by linarith)
      (show (1:ℝ) ≤ N by linarith [Q.size]),tol_small]

theorem slow (s : (D.wave u).Return) : 10000 ≤ s.len := by
  by_contra! h
  unfold Pulse.Return.len at h
  have hl := D.lower (show u ≤ s.n-1 by have := s.after; omega)
  rw [Nat.cast_sub (by have := s.after; omega : 1 ≤ s.n),Nat.cast_one] at hl
  have hn : (s.n:ℝ) < u + (20001:ℝ) := by linarith [s.lower]
  have hn' : s.n < u+20001 := by exact_mod_cast hn
  let p := D.wave u
  have hv (i : ℕ) (hi : u+1 ≤ i) (hj : i ≤ s.n) :
      1-((i:ℝ)-u)/1000000 ≤ p.v i := by
    induction i,hi using Nat.le_induction with
    | base =>
      rw [p.free]
      push_cast; norm_num
    | succ i hi ih =>
      have hm := Q.small hi (by have := Q.large; omega)
      have hx : max 0 (p.y i) ≤ 10000 :=
        max_le (by norm_num) (by linarith [p.up i,s.prior (show i < s.n from hj)])
      have hr := mul_le_mul hm hx (le_max_left _ _) (by norm_num)
      rw [p.flow.kick]
      push_cast
      unfold spring
      linarith [ih (by omega)]
  have hh := s.speed
  unfold Pulse.Return.G at hh
  linarith [hv s.n s.after le_rfl]

theorem launch (he : D.dur N u ≤ N/5) (hi : u ≤ i) (hj : i ≤ u+N) :
    ∃ s : (D.wave i).Return, s.len = D.dur N i ∧ s.n ≤ i+N := by
  apply uncapped
  linarith [(abs_le.mp (Q.compare hi hj)).2,Q.size]

theorem spent (hi : u ≤ i) (hj : i ≤ j) (hk : j ≤ u+N) :
    (∑ k ∈ Ico i j, D.driftCost R N k) < tolerance := by
  have h := Q.right
  have hg := Q.left
  have h0 := (pot_mono Q.K hg hi (by omega : i+N ≤ B)).2.2
  have h1 := (pot_mono Q.K (by omega : A ≤ j) (by omega : j ≤ u+2*N)
    (by omega : u+2*N+N ≤ B)).2.2
  have h2 := (pot_mono Q.K (hg.trans hi) hj (by omega : j+N ≤ B)).1
  linarith [Q.bound,mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sub_nonneg.mpr (Q.K.mono hj))]

theorem choose (he : D.dur N u ≤ N/5) (hp : 10000 ≤ D.dur N u)
    {c : ℝ} (hc : 40 ≤ c) (hc' : c ≤ 45) :
    ∃ (a : ℕ) (s : (D.wave a).Return), u ≤ a ∧ a ≤ u+N ∧
      c*D.dur N u ≤ 100*(D.x a-D.x u) ∧ 100*(D.x a-D.x u) ≤ (c+1)*D.dur N u ∧
      D.dur N u-1 ≤ s.len ∧ s.len ≤ D.dur N u+1 ∧
      liftSize/10 ≥ D.dur N u*(1-s.G) ∧ s.n ≤ a+N := by
  let P := D.dur N u
  have hp' : 0 < P := by unfold P; linarith
  have h0 := mul_le_mul_of_nonneg_right hc hp'.le
  have h1 := mul_le_mul_of_nonneg_right hc' hp'.le
  change 10000 ≤ P at hp
  change P ≤ N/5 at he
  obtain ⟨i,hi,hil,hih⟩ := D.locate u (show D.x u ≤ D.x u+c*P/100 by linarith)
  obtain ⟨j,hj,hjl,hjh⟩ := D.locate u (show D.x u ≤ D.x u+(c+3/4)*P/100 by linarith)
  have hij : i ≤ j := D.inc.le_iff_le.mp (by linarith)
  have hn : j ≤ u+N := by
    have hb := D.lower hj
    have ht : (j:ℝ) ≤ u+(N:ℝ) := by linarith
    exact_mod_cast ht
  have hlen : P ≤ 200*((j:ℝ)-i) := by linarith [D.upper hij]
  have hx : ∃ a ∈ Ico i j, P*(2*D.driftCost R N a) ≤ liftSize/10 := by
    by_contra! hw
    have hsum := sum_le_sum (s := Ico i j)
      (f := fun _ => liftSize/10) (g := fun k => P*(2*D.driftCost R N k)) (fun k hk => (hw k hk).le)
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hij,← mul_sum,← mul_sum] at hsum
    have hl := mul_lt_mul_of_pos_left (Q.spent hi hij hn) hp'
    unfold tolerance at hl
    linarith [mul_le_mul_of_nonneg_right hlen lift_pos.le,mul_pos hp' lift_pos]
  obtain ⟨a,ha,hv⟩ := hx
  obtain ⟨hia,haj⟩ := mem_Ico.mp ha
  have ha0 := hi.trans hia
  have ha1 := haj.le.trans hn
  obtain ⟨s,hs,hs'⟩ := Q.launch he ha0 ha1
  have hd : D.dur N (a+1) < N/4 := by
    have hh := Q.compare (i := a+1) (by omega) (by omega)
    change D.dur N u ≤ N/5 at he
    linarith [(abs_le.mp hh).2,Q.size]
  have hcst := (drift_bound Q.K (Q.left.trans ha0) (by have := Q.right; omega) hd).2 s
  have hh := (abs_le.mp (Q.compare ha0 ha1))
  refine ⟨a,s,ha0,ha1,?_,?_,by linarith [hh.1],by linarith [hh.2],?_,hs'⟩
  · change c*P ≤ _; linarith [D.inc.monotone hia]
  · change _ ≤ (c+1)*P
    linarith [D.inc haj]
  · exact (mul_le_mul_of_nonneg_left hcst hp'.le).trans hv
end C35b.Grid.Quiet
