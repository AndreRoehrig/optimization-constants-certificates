module

public import C100a.Radii

@[expose] public section

namespace C100a.Radial
open Jet
noncomputable section

theorem grid_pos : 0 < (grid:ℝ) := by norm_num [grid,steps,rs]

theorem round_error (x : Int) :
    |(x:ℝ)/grid - ((x / (grid:Int) : Int):ℝ)| ≤ 1 := by
  have hp : 0 < (grid:Int) := by norm_num [grid,steps,rs]
  have ha := (Int.cast_le (R:=ℝ)).mpr (Int.emod_nonneg x hp.ne')
  have hb := (Int.cast_lt (R:=ℝ)).mpr (Int.emod_lt_of_pos x hp)
  have hc := congrArg (Int.cast (R:=ℝ)) (Int.mul_ediv_add_emod x (grid:Int))
  simp only [Int.cast_natCast,Int.cast_add,Int.cast_mul,Int.cast_zero] at ha hb hc
  rw [div_sub' grid_pos.ne',abs_div,abs_of_pos grid_pos,div_le_iff₀ grid_pos]
  apply abs_le.mpr
  constructor <;> linarith

theorem horner_error (p : Coefs) {z : Nat} (hz : z < grid) :
    |eval p ((z:ℝ)/grid) - (horner z p:ℝ)| ≤ (p.length:ℝ) := by
  induction p with
  | nil => simp [eval,horner]
  | cons a p ih =>
    have h1 : |(z:ℝ)/grid| ≤ 1 := by
      rw [abs_of_nonneg (by positivity),div_le_iff₀ grid_pos,one_mul]
      exact_mod_cast hz.le
    have h2 := mul_le_mul h1 ih (abs_nonneg _) (by norm_num)
    rw [← abs_mul,one_mul] at h2
    have h3 := round_error ((z:Int) * horner z p)
    rw [Int.cast_mul, Int.cast_natCast] at h3
    rw [eval,horner, Int.cast_add, add_sub_add_left_eq_sub,List.length_cons,
      Nat.cast_add,Nat.cast_one]
    refine (abs_sub_le _ (((z:ℝ)*horner z p)/grid) _).trans (add_le_add ?_ h3)
    rw [mul_sub,div_mul_eq_mul_div,div_mul_eq_mul_div] at h2
    rw [div_mul_eq_mul_div]
    exact h2

def arg (k : Nat) : ℝ := (k:ℝ)/steps

theorem arg_zero : arg 0 = 0 := by simp [arg]

theorem arg_mono {i j : Nat} (h : i ≤ j) : arg i ≤ arg j :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) steps_pos.le

theorem arg_max : arg (stop*steps) = (stop:ℝ) := by
  unfold arg
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ steps_pos.ne']

theorem sample_aux (W : Wave) {tbl : Table} (hv : validate tbl = true)
    (hs : tbl.size ≤ 40000) (n z : Nat) (hn : n < tbl.size) (hm : z < grid) :
    |W.J ((n:ℝ)+z/(grid:ℝ)) - (horner z (piece tbl n):ℝ)/factor| ≤ 1/(5*10^8) := by
  have ht : (z:ℝ)/grid ∈ Set.Icc (0:ℝ) 1 := by
    exact ⟨by positivity, (div_le_iff₀ grid_pos).mpr (by rw [one_mul];exact_mod_cast hm.le)⟩
  have h := (approx_error W hv hs n hn _ ht).1
  have ph := (table_spec hv n hn).2
  simp only [validPiece,Bool.and_eq_true,decide_eq_true_eq] at ph
  have sz : ((piece tbl n).length:ℝ) ≤ 40 := by exact_mod_cast ph.2
  have rh := (horner_error (piece tbl n) hm).trans sz
  have h2 : |approx (piece tbl n) (z/(grid:ℝ)) - (horner z (piece tbl n):ℝ)/factor| ≤
      40/(factor:ℝ) := by
    unfold approx
    rw [← sub_div, abs_div,abs_of_pos factor_pos]
    exact div_le_div_of_nonneg_right rh factor_pos.le
  exact (abs_sub_le _ _ _).trans ((add_le_add h h2).trans (by norm_num [factor]))

theorem split_coordinate (k g : Nat) (hg : 0 < (g:ℝ)) :
    (↑(k/g):ℝ) + (↑(k%g):ℝ)/g = k/(g:ℝ) := by
  rw [← mul_div_cancel_right₀ (↑(k/g):ℝ) hg.ne', ← add_div]
  congr 1
  rw [add_comm,mul_comm]
  exact_mod_cast Nat.mod_add_div k g

theorem sample_error (W : Wave) {tbl : Table} (hv : validate tbl = true)
    (hs : tbl.size = Radial.length) (k : Nat) (hk : k < Radial.length * grid) :
    |W.J ((k:ℝ)/grid) - (sample tbl k:ℝ)/factor| ≤ 1/(5*10^8) := by
  have hg : 0 < grid := by decide
  have hn : k / grid < tbl.size := by rw [hs, Nat.div_lt_iff_lt_mul hg]; exact hk
  have e := sample_aux W hv (by rw [hs];decide) _ _ hn (Nat.mod_lt k hg)
  rw [split_coordinate k grid grid_pos] at e
  exact e

theorem endpoint_error (W : Wave) {tbl : Table} (hv : validate tbl = true)
    (hs : tbl.size = Radial.length) {sc : Nat} (hsc : 0 < sc) {q : Key}
    (hq : goodRadius sc q = true) {k : Nat} (hk : k ≤ stop*steps) :
    |projected W sc (arg k) q - (sample tbl (rd sc q * k):ℝ)/factor| ≤ 1/(4*10^8) := by
  obtain ⟨h1,h2⟩ := radius_bounds hsc hq
  simp only [goodRadius,Bool.and_eq_true,decide_eq_true_eq] at hq
  have hm : rd sc q * k < Radial.length * grid := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left (rd sc q) hk) ?_
    rw [← Nat.mul_assoc, grid,Nat.mul_comm steps rs, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hq.2 (by decide)
  have he := sample_error W hv hs _ hm
  unfold projected
  refine (abs_sub_le _ _ _).trans ((add_le_add_right he _).trans ?_)
  have hl := wave_lipschitz W (radius sc q * arg k) (↑(rd sc q*k)/grid)
  have hid : (↑(rd sc q*k):ℝ)/grid = (rd sc q:ℝ)/rs * arg k := by
    unfold arg grid
    push_cast
    rw [mul_comm (steps:ℝ),div_mul_div_comm]
  rw [hid, ← sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h1),
    abs_of_nonneg (show 0 ≤ arg k by unfold arg; positivity)] at hl
  have hb := mul_le_mul_of_nonneg_left ((arg_mono hk).trans_eq arg_max) (sub_nonneg.mpr h1)
  have ho : radius sc q - (rd sc q:ℝ)/rs ≤ 1/(rs:ℝ) := by
    apply sub_le_iff_le_add.mpr
    rw [← add_div,add_comm]
    exact h2
  have hu := hl.trans (hb.trans (mul_le_mul_of_nonneg_right ho (Nat.cast_nonneg _)))
  rw [hid]
  norm_num [rs,stop] at hu ⊢
  linarith

end
end C100a.Radial
