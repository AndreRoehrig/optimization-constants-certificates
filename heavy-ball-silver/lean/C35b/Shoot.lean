import C35b.Descent
import C35b.Rectangle
import C35b.Accounting
noncomputable section
namespace C35b.Bend
variable {S : List Step} {l t : ℕ} {e a U W : ℝ}

def floorU (e : ℝ) := (e + (top e + e) / slack e + top e/e)/(1-e)
def ceiling (e : ℝ) := top e + 2 + floorU e/e
def overhead (e : ℝ) := 2*(e + ceiling e/e) + 2/e

theorem one_sub (he : Small e) : 0 < 1-e := by linarith [he.2]
theorem floor_pos (he : Small e) : 0 < floorU e := by
  have h1 := he.1
  have h2 := slack_pos he
  have h3 := zero_lt_one.trans (top_gt he)
  exact div_pos (by positivity) (one_sub he)

theorem ceil_pos (he : Small e) : 0 < ceiling e := by
  have h1 := he.1
  have h2 := floor_pos he
  have h3 := zero_lt_one.trans (top_gt he)
  unfold ceiling; positivity

theorem overhead_ge (he : Small e) : 2/e ≤ overhead e := by
  have h1 := he.1
  have h2 := ceil_pos he
  exact le_add_of_nonneg_left (by positivity)

theorem floor_ready (he : Small e) (ha : a ≤ e) (hu : floorU e ≤ U) (hw : W ≤ top e) :
    e ≤ (1-a)*U-W/e ∧ W+e ≤ slack e * ((1-a)*U-W/e) := by
  have hd := slack_pos he
  have hp := zero_lt_one.trans (top_gt he)
  have ht := he.1
  have h1 := (div_le_iff₀ (one_sub he)).mp hu
  have h2 := mul_le_mul_of_nonneg_right (sub_le_sub le_rfl ha : 1-e ≤ 1-a)
    ((floor_pos he).le.trans hu)
  have h3 := div_le_div_of_nonneg_right hw ht.le
  have hh : (top e+e)/slack e ≤ (1-a)*U-W/e := by linarith
  exact ⟨by linarith [show 0 < (top e+e)/slack e by positivity],
    (show W+e ≤ top e+e by linarith).trans ((div_le_iff₀' hd).mp hh)⟩

theorem shoot (S : List Step) (he : Small e) (hl : l ≤ t) (ha : 0 ≤ a) (ha' : a ≤ e) :
    ∃ U W : ℝ, ∃ b : Arc S l e a U W,
      0 < U ∧ 1 ≤ W ∧ W ≤ ceiling e * reach S l t ∧ b.u t = e ∧ b.w t = 1 := by
  let R := reach S l t
  let A := charge S l t
  have hR : 1 ≤ R := reach_ge S hl
  have hA : 0 ≤ A := charge_pos S l t
  have h0 := he.1
  have hR0 : 0 < R := by linarith
  have hRa : 0 < R-a := by linarith [he.2]
  have hf := floor_pos he
  have htop := top_gt he
  let L := if R * floorU e < e*A/2 then floorU e else 0
  let D := if R * floorU e < e*A/2 then top e else 2+A/2
  have hd : 1 < D := by unfold D; split <;> linarith
  have hl0 : 0 ≤ L := by unfold L; split <;> linarith
  have hc : D ≤ ceiling e * R := by
    have hq : 0 < floorU e/e := div_pos hf h0
    have hh := le_mul_of_one_le_right (by linarith : 0 ≤ top e+2) hR
    unfold D ceiling
    split
    · linarith [mul_pos hq hR0]
    · rename_i hle
      have ht : A/2 ≤ floorU e/e * R := by
        rw [div_mul_eq_mul_div,le_div_iff₀ h0]; linarith
      linarith
  let H := L + (e+1+D/e+(1+e)*A/2)/(R-a)
  have hD : 0 < D := by linarith
  have hH : L < H := lt_add_of_pos_right _ (by positivity)
  let b (z : ℝ×ℝ) := getArc S he l a z
  let F (z : ℝ×ℝ) := (b z).u t - e
  let G (z : ℝ×ℝ) := (b z).w t - 1
  have Hf : Continuous F := (orbit_cont S he l a t).fst.fst.sub continuous_const
  have Hg : Continuous G := (orbit_cont S he l a t).fst.snd.sub continuous_const
  have left (y) (hy : y ∈ Set.Icc 1 D) : F (L,y) < 0 := by
    change (b (L,y)).u t - e < 0
    have hy' : 0 < y/e := div_pos (zero_lt_one.trans_le hy.1) h0
    let B := b (L,y)
    have hU : B.u t ≤ (R-a)*L-y/e := (B.high he hl).2.2.1
    by_cases hb : R * floorU e < e*A/2
    · have heq : L = floorU e := by simp [L,hb]
      have hdy : y ≤ top e := hy.2.trans_eq (show D = top e by simp [D,hb])
      have hu : e ≤ B.u l := B.hu.symm ▸ (floor_ready he ha' heq.ge hdy).1
      apply sub_neg.mpr
      by_contra! hh
      have hn : B.u t ≤ (R-a)*L-y/e - e*A/2 := B.stop he hl hu hh
      have hv := congrArg (fun s => (R-a)*s) heq
      change e ≤ B.u t at hh
      linarith [mul_nonneg ha hf.le]
    · have heq : L = 0 := by simp [L,hb]
      change B.u t - e < 0
      have h2 : B.u t ≤ (R-a)*L-y/e := (B.high he hl).2.2.1
      linarith [show (R-a)*L=0 by rw [heq,mul_zero]]
  have right (y) (hy : y ∈ Set.Icc 1 D) : 0 < F (H,y) := by
    have h1 : (R-a)*H = (R-a)*L+(e+1+D/e+(1+e)*A/2) := by
      unfold H; rw [mul_add,mul_div_cancel₀ _ hRa.ne']
    have h2 : (R-a)*H - y/e - (1+e)*A/2 ≤ (b (H,y)).u t :=
      ((b (H,y)).high he hl).2.2.2
    unfold F
    linarith [div_le_div_of_nonneg_right hy.2 h0.le, mul_nonneg hRa.le hl0]
  have bottom (x) (_ : x ∈ Set.Icc L H) : G (x,1) ≤ 0 :=
    sub_nonpos.mpr (((b (x,1)).high he hl).1)
  have upper (x) (hx : x ∈ Set.Icc L H) (h : 0 ≤ F (x,D)) : 0 < G (x,D) := by
    apply sub_pos.mpr
    by_cases hb : R * floorU e < e*A/2
    · have heq : D = top e := by simp [D,hb]
      obtain ⟨h1,h2⟩ := floor_ready he ha'
        ((show floorU e = L by simp [L,hb]).le.trans hx.1) heq.le
      apply (b (x,D)).turn he hl heq
      · rw [(b _).hu]; exact h1
      · rw [(b _).hu]; exact h2
      · exact sub_nonneg.mp h
    · have heq : D = 2+A/2 := by simp [D,hb]
      have h3 : D-A/2 ≤ (b (x,D)).w t := ((b (x,D)).high he hl).2.1
      linarith
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,h1,h2⟩ := Rectangle.root hH hd Hf Hg left right bottom upper
  have hu : (b (x,y)).u t = e := sub_eq_zero.mp h1
  have hw : (b (x,y)).w t = 1 := sub_eq_zero.mp h2
  have hx' : (b (x,y)).u t ≤ (R-a)*x-y/e := ((b (x,y)).high he hl).2.2.1
  have hy1 : 1 ≤ y := hy.1
  have ht0 : 0 < x := by
    apply pos_of_mul_pos_right _ hRa.le
    linarith [div_pos (zero_lt_one.trans_le hy1) h0]
  exact ⟨x,y,b (x,y),ht0,hy1,hy.2.trans hc,hu,hw⟩

end C35b.Bend
