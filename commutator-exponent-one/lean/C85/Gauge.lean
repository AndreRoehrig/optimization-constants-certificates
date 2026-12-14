module

public import C85.Reduction

@[expose] public section
noncomputable section
namespace C85
open PowerSeries
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Good (n : ℕ) (q : ℝ) (u v w : Op H) (f : PowerSeries (Op H)) :=
  coeff 0 f = 1 ∧ Grows n q f ∧
  (pencil u v + X^2)*f = f*pencil u w + deriv (n:ℝ)⁻¹ f

theorem commute_diff {A : Type} [Ring A] {d : A} {l k : A⟦X⟧}
    (hl : ∀ i, Commute d (coeff i l)) (hk : ∀ i, Commute d (coeff i k)) (m : ℕ) :
    Commute d (coeff m (defect l k)) := by
  rw [defect,coeff_mk]
  apply ((hl _).sub_right (hk _)).add_right
  split
  · exact Commute.one_right _
  · exact Commute.zero_right _

theorem rescale {B p : ℝ} (hb : 1 ≤ B) (hp : 1 ≤ p) :
    B ≤ 2*(2*B^3*p) := by
  have h := le_self_pow₀ hb (show (3:ℕ) ≠ 0 by decide)
  nlinarith [le_mul_of_one_le_right (show 0 ≤ B^3 by positivity) hp]

theorem assemble {M K n : ℕ} [Nontrivial H] (F : Frame H ι) (P : Net M K)
    (hK : 1 ≤ K) (hn : 0 < n) {p : ℝ} (hp : 1 ≤ p) (hpn : (n:ℝ) ≤ p^K)
    {R : ℝ} (hr : 0 ≤ R) {b : Assign M K} (hb : Limited b R)
    (he : ∀ m, m ≤ K → P.Agree (n:ℝ)⁻¹ b m) :
    let B := cap M K R
    ∃ (u v w : Op H) (f : PowerSeries (Op H)),
      ‖u‖ ≤ 2*(K:ℝ)+2 ∧ ‖v‖ ≤ B ∧ Good n (16*B^3*p) u v w f := by
  intro B
  have hB : 1 ≤ B := (cap_ge hr).1
  have h0 := zero_le_one.trans hB
  have hlabel (z : Vertex) : |P.label z| ≤ 2*(K:ℝ)+2 :=
    (P.chart z).size none
  obtain ⟨u,hu,hdu⟩ := F.diagonal _ (by positivity) hlabel
  obtain ⟨v,g,l,hv,hg,eg,bg,bl,dl⟩ := reduction F P false hn hr hb hdu
  obtain ⟨w,h,k,_,hh,eh,bh,bk,dk⟩ := reduction F P true hn hr hb hdu
  have ee (m : ℕ) (hm : m ≤ K) :
      coeff m l + (if m = 1 then 1 else 0) = coeff m k := by
    apply F.ext
    intro z i
    rw [add_apply,dl m z i,dk m z i,← P.val_match _ _ m (he m hm)]
    split <;> simp [add_smul]
  have e0 : coeff 0 l = coeff 0 k := by simpa using ee 0 (by omega)
  have ed : coeff 0 (defect l k) = 0 := by
    have e := ee 1 hK
    simp only [ite_true] at e
    rw [defect,coeff_mk]
    simp only [zero_add,ite_true,← e]; abel
  let r := flow n (defect l k)
  have dr := remove_defect n hn u l k e0 ed
    (commute_diff (fun i => Diag.comm hdu (dl i)) (fun i => Diag.comm hdu (dk i)))
    (fun j => commute_diff (fun i => (dl j).comm (dl i)) (fun i => (dl j).comm (dk i)))
  have br := grow_defect hB hp hpn ee bl bk
  let A := 2*(2*B^3*p)
  have ha : B ≤ A := rescale hB hp
  have ha0 := h0.trans ha
  refine ⟨u,v,w,divide (g*r) h,hu,hv,?_,?_,gauge eg eh hh r dr⟩
  · have e := congrArg (coeff 0) (divide_eq (g*r) _ hh)
    rw [coeff_mul0,hh,mul_one,coeff_mul0,hg,one_mul] at e
    rw [e,show r = flow n (defect l k) from rfl,flow,coeff_mk,run]
  · have bgr : Grows n (2*A) (g*r) := grow_mul ha0 (bg.mono h0 ha) br
    rw [show 16*B^3*p = 2*(2*A) by unfold A; ring]
    exact grow_divide (by positivity) bgr (bh.mono h0 (by linarith))

theorem gauge_exists (K : ℕ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ¬Module.Finite ℂ H → ∀ n : ℕ, 0 < n → ∀ p : ℝ, 1 ≤ p → (n:ℝ) ≤ p^K →
      ∃ (u v w : Op H) (f : PowerSeries (Op H)),
      ‖u‖ ≤ C ∧ ‖v‖ ≤ C ∧ Good n (C*p) u v w f := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2 * Chart.gap K ^ K)
  have hm : Chart.Many M K := hM.le
  have hm0 : 0 < M := by
    have : 0 < (M:ℝ) := lt_trans (by unfold Chart.gap; positivity) hM
    exact_mod_cast this
  let : NeZero M := ⟨hm0.ne'⟩
  let : NeZero K := ⟨Nat.ne_of_gt hK⟩
  have he : Nonempty (Slot M K × ℕ ≃ ℕ) := by
    rw [← Cardinal.eq,Cardinal.mk_eq_aleph0,Cardinal.mk_eq_aleph0]
  let P : Net M K := ⟨he.some⟩
  obtain ⟨R,hr,hex⟩ := P.assign hm K le_rfl
  let B := cap M K R
  have hB : 1 ≤ B := (cap_ge hr).1
  let C := 2*(K:ℝ)+2 + B + 16*B^3
  have hC : 1 ≤ C := by unfold C; linarith [show 0 ≤ B^3 by positivity, Nat.cast_nonneg (α := ℝ) K]
  refine ⟨C,hC,?_⟩
  intro H _ _ _ hH n hn p hp he
  have : Nontrivial H := not_subsingleton_iff_nontrivial.mp
    (fun h => hH (by have := h; infer_instance))
  obtain ⟨ι,⟨F⟩⟩ := frame_exists hH
  have h1 : |(n:ℝ)⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  obtain ⟨b,hb,hbe⟩ := hex _ h1
  obtain ⟨u,v,w,f,hu,hv,hf0,hg,heq⟩ := assemble F P hK hn hp he hr hb hbe
  have hh : 0 ≤ B^3 := by positivity
  have hk := Nat.cast_nonneg (α := ℝ) K
  change ‖v‖ ≤ B at hv
  refine ⟨u,v,w,f,?_,?_,hf0,?_,heq⟩
  · unfold C; linarith
  · unfold C; linarith
  · change Grows n (16*B^3*p) f at hg
    exact hg.mono (by positivity) (mul_le_mul_of_nonneg_right (by unfold C; linarith)
      (by positivity))

end C85
