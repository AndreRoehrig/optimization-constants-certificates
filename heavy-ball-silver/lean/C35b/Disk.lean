import C35b.Limit
/- The convex slope set for a two-coordinate link, with a free parameter e. -/
noncomputable section
namespace C35b.Bend
open Set Filter
open scoped Topology

abbrev Small (e : ℝ) := e ∈ Ioo (0:ℝ) (1/10)
def radiusSq (e : ℝ) := (1+e)^2 + e^2

structure Allowed (e p q : ℝ) : Prop where
  p0 : 0 ≤ p
  q0 : 0 ≤ q
  cone : e*q ≤ p
  disk : p^2 + (q+e)^2 ≤ radiusSq e

def domain (e : ℝ) : Set (ℝ × ℝ) := {z | Allowed e z.1 z.2}
variable {e p q u w x y : ℝ}

theorem zero_allowed (e : ℝ) : Allowed e 0 0 :=
  ⟨le_rfl,le_rfl,by simp,by unfold radiusSq; nlinarith [sq_nonneg (1+e)]⟩

theorem target_allowed (he : Small e) : Allowed e e 1 :=
  ⟨he.1.le,zero_le_one,by simp,by unfold radiusSq; linarith⟩

theorem Allowed.pmax (h : Allowed e p q) (he : Small e) : p ≤ 1+e := by
  have hd := h.disk
  unfold radiusSq at hd
  nlinarith [he.1,h.q0]

theorem Allowed.qmax (h : Allowed e p q) (he : Small e) : q ≤ 1 := by
  have hd := h.disk
  unfold radiusSq at hd
  by_contra! hq
  have hp := mul_le_mul_of_nonneg_left hq.le he.1.le
  rw [mul_one] at hp
  nlinarith [hp.trans h.cone,he.1]

theorem Allowed.change (h : Allowed e p q) (he : Small e) : Allowed e e q :=
  ⟨he.1.le,h.q0,mul_le_of_le_one_right he.1.le (h.qmax he),by
    unfold radiusSq; nlinarith [h.q0, he.1, h.qmax he]⟩

theorem Allowed.remove (h : Allowed e p q) (he : Small e) : Allowed e p 0 :=
  ⟨h.p0,le_rfl,by simpa using h.p0,by nlinarith [h.disk,h.q0,he.1]⟩

theorem domain_compact (he : Small e) : IsCompact (domain e) := by
  have hd : domain e =
      {z : ℝ×ℝ | 0 ≤ z.1} ∩ {z | 0 ≤ z.2} ∩ {z | e*z.2 ≤ z.1} ∩
      {z | z.1^2 + (z.2+e)^2 ≤ radiusSq e} := by
    ext z
    exact ⟨fun h => ⟨⟨⟨h.p0,h.q0⟩,h.cone⟩,h.disk⟩,
      fun h => ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩⟩
  have hc : IsClosed (domain e) := by
    rw [hd]
    exact (((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd)).inter
      (isClosed_le (continuous_const.mul continuous_snd) continuous_fst)).inter
      (isClosed_le (by fun_prop) continuous_const)
  refine (show IsCompact (Icc (0:ℝ) (1+e) ×ˢ Icc (0:ℝ) 1) from isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hc ?_
  exact fun z (h : Allowed e z.1 z.2) => ⟨⟨h.p0,h.pmax he⟩,⟨h.q0,h.qmax he⟩⟩

theorem Allowed.mix (h : Allowed e p q) (h' : Allowed e x y)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Allowed e ((1-t)*p+t*x) ((1-t)*q+t*y) := by
  have ht1 := sub_nonneg.mpr ht'
  refine ⟨add_nonneg (mul_nonneg ht1 h.p0) (mul_nonneg ht h'.p0),
    add_nonneg (mul_nonneg ht1 h.q0) (mul_nonneg ht h'.q0),?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left h.cone ht1, mul_le_mul_of_nonneg_left h'.cone ht]
  · have hv := mul_nonneg (mul_nonneg ht ht1)
      (add_nonneg (sq_nonneg (p-x)) (sq_nonneg (q-y)))
    linarith [mul_le_mul_of_nonneg_left h.disk ht1, mul_le_mul_of_nonneg_left h'.disk ht]

def score (u w p q : ℝ) := p*u + q*w - (p^2+q^2)/2

structure Best (e u w p q : ℝ)  : Prop extends Allowed e p q where
  optimal : ∀ x y, Allowed e x y → score u w x y ≤ score u w p q

theorem exists_best (he : Small e) (u w : ℝ) : ∃ z : ℝ×ℝ, Best e u w z.1 z.2 := by
  obtain ⟨z,hz,hm⟩ := (domain_compact he).exists_isMaxOn
    ⟨(0,0),zero_allowed e⟩ (f := fun z => score u w z.1 z.2) (show Continuous (fun z : ℝ×ℝ => score u w z.1 z.2) from by unfold score; fun_prop).continuousOn
  exact ⟨z,hz,fun x y h => hm (show (x,y) ∈ domain e from h)⟩

theorem Best.normal (h : Best e u w p q) (hz : Allowed e x y) :
    (u-p)*(x-p)+(w-q)*(y-q) ≤ 0 := by
  let f (t : ℝ) := (u-p)*(x-p)+(w-q)*(y-q) - t*((x-p)^2+(y-q)^2)/2
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (show Continuous f by unfold f; fun_prop).continuousAt.continuousWithinAt
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t h'
    have hm := h.optimal _ _ (h.toAllowed.mix hz h'.1.le h'.2.le)
    unfold score at hm
    apply le_of_mul_le_mul_left _ h'.1
    unfold f
    linarith
  simpa [f] using le_of_tendsto ht hh

theorem Best.control {u' w' : ℝ} (h : Best e u w p q) (h' : Best e u' w' x y) :
    (p-x)^2+(q-y)^2 ≤ (u-u')^2+(w-w')^2 := by
  linarith [h.normal h'.toAllowed, h'.normal h.toAllowed,
    sq_nonneg ((p-x)-(u-u')),sq_nonneg ((q-y)-(w-w'))]

theorem Best.identity (h : Best e u w p q) (ha : Allowed e u w) : p=u ∧ q=w := by
  have hh := h.normal ha
  constructor <;> nlinarith [sq_nonneg (u-p),sq_nonneg (w-q)]

theorem Best.first (h : Best e u w p q) (he : Small e) (hu : e ≤ u) : e ≤ p := by
  have hh := h.normal (h.toAllowed.change he)
  by_contra! h'
  nlinarith

theorem Best.off (h : Best e u w p q) (he : Small e) (hw : w ≤ 0) : q = 0 := by
  have hh := h.normal (h.toAllowed.remove he)
  nlinarith [h.q0]

theorem Best.zero (h : Best e u w p q) (hu : u ≤ 0)
    (hw : e*u+w ≤ 0) : p=0 ∧ q=0 := by
  have hh := h.normal (zero_allowed e)
  have ha : u*p+w*q ≤ 0 := by
    linarith [mul_nonpos_of_nonpos_of_nonneg hu (sub_nonneg.mpr h.cone),
      mul_nonpos_of_nonpos_of_nonneg hw h.q0]
  constructor <;> nlinarith [sq_nonneg p,sq_nonneg q]

end C35b.Bend
