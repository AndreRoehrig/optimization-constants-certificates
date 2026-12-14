module
public import New617.Extend
@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA
set_option maxHeartbeats 2200000
private lemma blend {a b x y z : ℝ} (an : 0 ≤ a) (bn : 0 ≤ b) (ab : 0 < a+b)
    (h : (a+b)*z = a*x+b*y) (xp : 0 < x) (yp : 0 < y) :
    0 < z ∧ ∀ c : ℝ, 0 ≤ c → (a+b)*(c/z) ≤ a*(c/x)+b*(c/y) := by
  have p : 0 < z := by
    apply pos_of_mul_pos_right _ ab.le
    rw [h]
    rcases an.eq_or_lt with eq|gt
    · rw [← eq,zero_mul,zero_add]
      exact mul_pos (by linarith only [ab,eq]) yp
    exact add_pos_of_pos_of_nonneg (mul_pos gt xp) (mul_nonneg bn yp.le)
  refine ⟨p,fun c cn => ?_⟩
  have e : a*(c/x)+b*(c/y)-(a+b)*(c/z) = a*b*c*(x-y)^2/((a+b)*x*y*z) := by
    field_simp
    linear_combination (a*c*y+b*c*x)*h
  exact sub_nonneg.mp (e.symm ▸ (by positivity : 0 ≤ a*b*c*(x-y)^2/((a+b)*x*y*z)))

variable {u : Setup}
abbrev singleOK (u : Setup) (D E f z : ℝ) := OneTest u.C1 u.W u.single.M u.θ D E f z
lemma betweenTests {l r z D E f d1 e1 f1 d2 e2 f2 : ℝ}
    (lo : l ≤ z) (hi : z ≤ r) (sep : l < r)
    (a : singleOK u d1 e1 f1 l) (b : singleOK u d2 e2 f2 r)
    (hd : ((r-z)+(z-l))*D=(r-z)*d1+(z-l)*d2)
    (he : ((r-z)+(z-l))*E=(r-z)*e1+(z-l)*e2)
    (hf : ((r-z)+(z-l))*f=(r-z)*f1+(z-l)*f2) :
    singleOK u D E f z := by
  obtain ⟨da,ea,fa,a1,a2⟩ := a
  obtain ⟨db,eb,fb,b1,b2⟩ := b
  have p : 0 < (r-z)+(z-l) := by linarith only [sep]
  have mix := fun {x y t : ℝ} => blend (x:=x) (y:=y) (z:=t)
    (sub_nonneg.mpr hi) (sub_nonneg.mpr lo) p
  obtain ⟨en,ec⟩ := mix he ea eb
  obtain ⟨fn,fc⟩ := mix hf fa fb
  have combine {A B : ℝ} (pa : 0 ≤ A) (pb : 0 ≤ B)
      (x : A/e1+B/f1+u.single.M*(l-u.θ) < d1)
      (y : A/e2+B/f2+u.single.M*(r-u.θ) < d2) :
      A/E+B/f+u.single.M*(z-u.θ) < D := by
    apply lt_of_mul_lt_mul_left _ p.le
    rcases lo.eq_or_lt with eq|lt
    · have n : 0 < r-z := by linarith only [eq,sep]
      linarith only [ec A pa,fc B pb,hd,mul_lt_mul_of_pos_left x n,
        mul_le_mul_of_nonneg_left y.le (sub_nonneg.mpr lo)]
    linarith only [ec A pa,fc B pb,hd,mul_lt_mul_of_pos_left y (sub_pos.mpr lt),
      mul_le_mul_of_nonneg_left x.le (sub_nonneg.mpr hi)]
  refine ⟨(mix hd da db).1,en,fn,?_,combine (sub_nonneg.mpr u.Wle) u.Wp a2 b2⟩
  simpa only [zero_div,add_zero] using combine (u.Wp.trans u.Wle) le_rfl
    (by simpa only [zero_div,add_zero] using a1) (by simpa only [zero_div,add_zero] using b1)

lemma heavyTest {z : ℝ} (lo : u.σ ≤ z) (hi : z ≤ 1+u.plus) :
    singleOK u (z-u.single.D) (max z (1-u.minus-u.γ-z)) (max u.w (1-u.a-u.ξ-z)) z := by
  rcases le_total z ((1-u.minus-u.γ)/2) with h|h
  · rw [max_eq_right (by linarith only [h]),max_eq_right (by linarith only [h,u.range1])]
    rcases u.range0.eq_or_lt with e|lt
    · have v := le_antisymm (h.trans_eq e.symm) lo
      rw [v];exact u.h0
    exact betweenTests lo h lt u.h0 u.h1 (by ring) (by ring) (by ring)
  rw [max_eq_left (by linarith only [h])]
  rcases le_total z (1-u.a-u.ξ-u.w) with g|g
  · rw [max_eq_right (by linarith only [g])]
    rcases u.range1.eq_or_lt with e|lt
    · rw [le_antisymm (g.trans_eq e.symm) h];exact u.h1
    exact betweenTests h g lt u.h1 u.h2 (by ring) (by ring) (by ring)
  rw [max_eq_left (by linarith only [g])]
  rcases u.range2.eq_or_lt with e|lt
  · rw [le_antisymm hi (e ▸ g)];exact u.h3
  exact betweenTests g hi lt u.h2 u.h3 (by ring) (by ring) (by ring)

lemma lightTest {z : ℝ} (lo : u.σ ≤ z) (hi : z ≤ u.V+u.a*u.P) :
    singleOK u (1-u.minus-u.γ-z-u.single.D) (1-u.minus-u.γ-z) (z-u.a*u.P) z :=
  betweenTests lo hi u.hiPt u.l0 u.l1 (by ring) (by ring) (by ring)

namespace Model.Frame.State
variable {V : Type*} [Fintype V] {M : Model V} {r : ℕ} {F : M.Frame u r} {s : F.State}
  {I R : Finset V} {K : Finset (Finset V)} {z D E f : ℝ}

lemma Need.onePoint (n : s.Need I R K 1 z D E f u.single.D) (test : singleOK u D E f z) : False := by
  obtain ⟨dp,ep,fp,h,g⟩ := test
  refine n.exclude (a:=u.single) (C:=u.C1) (by simpa using u.fs)
    (by simp [u.v1]) le_rfl (by simpa using u.s1) u.s0 dp ep fp ?_
  intro P nn w
  norm_num only [Nat.cast_one,sub_self,mul_zero,zero_mul,zero_div,add_zero]
  rcases le_total E f with a|a
  · have b := div_le_div_of_nonneg_left nn ep a
    rw [sub_div]
    linarith only [b,h]
  have b := div_le_div_of_nonneg_left (sub_nonneg.mpr (w rfl rfl)) fp a
  rw [sub_div,sub_div] at b
  rw [sub_div] at g ⊢
  linarith only [b,g]

lemma Need.twoPoint (n : s.Need I R K 2 u.σ (1-2*(u.σ+u.γ)-u.minus-u.two.D)
    (1-2*(u.σ+u.γ)) (1-u.a-u.σ-u.ξ-u.lam) u.two.D) : False := by
  have b : 0 < 1-2*(u.σ+u.γ) := by linarith only [u.tpos,u.ft.dp,u.pm,u.pp,u.ep]
  refine n.exclude (a:=u.two) (C:=u.C2) (by simpa using u.ft)
    (by simp [u.v2]) (by decide) (by simpa using u.t1) u.t0 u.tpos b (b.trans_le u.tlist) ?_
  intro P nn _
  have h := div_le_div_of_nonneg_left nn b u.tlist
  rw [sub_div]
  norm_num only [Nat.cast_ofNat]
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  linarith only [u.tfinal,h]
end Model.Frame.State
end CaseA
