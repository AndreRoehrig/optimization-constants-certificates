module

public import C100aNative.Check
public import JointNative.Loader
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Transfer the finite integer inequalities to real-valued pair statistics. -/
namespace C100a

noncomputable section

def action (ws : List Weight) (F : Key → ℝ) : ℝ := (ws.map fun w => (w.2 : ℝ) * F w.1).sum

@[simp] theorem action_nil (F : Key → ℝ) : action [] F = 0 := by simp [action]

@[simp] theorem action_cons (w : Weight) (ws : List Weight) (F : Key → ℝ) :
    action (w :: ws) F = (w.2 : ℝ) * F w.1 + action ws F := by simp [action]

theorem action_append (s t : List Weight) (F : Key → ℝ) :
    action (s ++ t) F = action s F + action t F := by simp [action]

theorem group_keys (ws : List Weight) (s : Finset Key) (F : Key → ℝ)
    (hs : ∀ w ∈ ws, w.1 ∈ s) :
    action ws F = ∑ q ∈ s, (coeff q ws : ℝ) * F q := by
  induction ws with
  | nil => simp [coeff]
  | cons w ws ih =>
    have hw := hs w (by simp)
    have hws : ∀ z ∈ ws, z.1 ∈ s := fun z h => hs z (List.mem_cons_of_mem _ h)
    rw [action_cons, ih hws]
    have hc (q : Key) : coeff q (w::ws) = (if w.1 = q then w.2 else 0) + coeff q ws := by
      simp [coeff]
    simp_rw [hc, Int.cast_add, add_mul]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single_of_mem w.1 hw]
    · simp
    · intro q _ h
      simp [Ne.symm h]

theorem action_congr {u v : List Weight} (h : sameSums u v = true) (F : Key → ℝ) :
    action u F = action v F := by
  let s := ((u++v).map Prod.fst).toFinset
  rw [group_keys u s F (fun w hw => List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,List.mem_append_left _ hw,rfl⟩)),
      group_keys v s F (fun w hw => List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,List.mem_append_right _ hw,rfl⟩))]
  apply Finset.sum_congr rfl
  intro q hq
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  have he := List.all_eq_true.mp h x hx
  rw [beq_iff_eq.mp he]

def event (s : List Nat) (x : Bits) : ℝ := if hit x s then 1 else 0

/-- A law is specified only on the bounded observations used by this proof. -/
structure Law (scale : Nat) (P : Probe) (d : ℝ) (F : Key → ℝ) where
  E : (Bits → ℝ) → ℝ
  const : ∀ c : ℝ, E (fun _ => c) = c
  plus : ∀ f g, E (fun x => f x + g x) = E f + E g
  mul : ∀ c : ℝ, ∀ f, E (fun x => c * f x) = c * E f
  mono : ∀ f g, (∀ x, f x ≤ g x) → E f ≤ E g
  one : ∀ i, E (event [i]) = d
  two : ∀ i j, E (event [i,j]) = F (P.dist i j)
  tri : ∀ i j k, P.dist i j = ((scale : ℤ),0) → P.dist j k = ((scale : ℤ),0) →
    P.dist k i = ((scale : ℤ),0) → E (event [i,j,k]) = 0
  congruent : ∀ s t : List Nat, s.length = t.length →
    (∀ a ∈ s.zip t, ∀ b ∈ s.zip t, P.dist a.1 b.1 = P.dist a.2 b.2) →
    E (event s) = E (event t)

variable {sc : Nat} {P : Probe} {d : ℝ} {F : Key → ℝ}

def score (p : Poly) (x : Bits) : ℝ := (p.val x : ℝ)

theorem score_plus (p q : Poly) : score (p.plus q) = fun x => score p x + score q x := by
  funext x
  simp [score, Poly.val_plus]

theorem score_mono (w : Int) (s : List Nat) :
    score (.mono w s) = fun x => (w : ℝ) * event s x := by
  funext x
  simp [score, Poly.val_mono, event, apply_ite Int.cast]

theorem account (L : Law sc P d F) (r : Row) (p : Poly) (hr : r.good P sc = true) :
    L.E (score (r.insert p)) = L.E (score p) + (r.single : ℝ)*d +
      action (r.pair P).toList F := by
  cases r with
  | one w i =>
    simp [Row.insert, Row.single, Row.pair, score_plus, score_mono, L.plus, L.mul, L.one]
  | two w i j =>
    simp [Row.insert, Row.single, Row.pair, score_plus, score_mono, L.plus, L.mul, L.two]
  | tri w i j k =>
    simp only [Row.good, Bool.and_eq_true, beq_iff_eq] at hr
    simp [Row.insert, Row.single, Row.pair, score_plus, score_mono, L.plus, L.mul,
      L.tri i j k hr.1.1 hr.1.2 hr.2]
  | move w s t =>
    simp only [Row.good, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hr
    simp [Row.insert, Row.single, Row.pair, score_plus, score_mono, L.plus, L.mul,
      L.congruent s t hr.1 hr.2, -neg_mul]
    ring

theorem accumulate (L : Law sc P d F) (rs : List Row) (p : Poly)
    (h : rs.all (Row.good P sc) = true) :
    L.E (score (rs.foldl Row.insert p)) =
      L.E (score p) + ((rs.map Row.single).sum : Int) * d +
        action (rs.filterMap (Row.pair P)) F := by
  induction rs generalizing p with
  | nil => simp
  | cons r rs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.foldl_cons, ih _ h.2, account L r p h.1]
    cases hr : r.pair P <;> simp [List.filterMap, hr] <;> ring

variable {witness : Joint.Pair}

theorem finite_probe (L : Law sc P d F) (h : Joint.checkProbe witness sc P = true) :
    (P.single : ℝ)*d + action P.pairs F ≤ (P.bound : ℝ) := by
  have a := Joint.probe_sound h
  have H := L.mono (score P.poly) (fun _ => (P.bound : ℝ)) (fun x =>
    Int.cast_le.mpr (a.2 x))
  rw [L.const, Probe.poly, accumulate L P.rows _ a.1] at H
  have hz : score (.const 0) = fun _ => 0 := by ext; simp [score, Poly.val]
  rw [hz, L.const, zero_add] at H
  exact H

theorem combine (ps : List Probe)
    (laws : ∀ p ∈ ps, Nonempty (Law sc p d F))
    (h : ps.all (Joint.checkProbe witness sc) = true) :
    (((ps.map Probe.single).sum : Int) : ℝ)*d +
      action (ps.flatMap Probe.pairs) F ≤ (((ps.map Probe.bound).sum : Int) : ℝ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨l⟩ := laws p (by simp)
    have ha := finite_probe l h.1
    have hb := ih (fun z hz => laws z (List.mem_cons_of_mem _ hz)) h.2
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, action_append, Int.cast_add]
    linarith

theorem finite_inequality {c : Cert} (hc : Joint.check witness c = true)
    (laws : ∀ p ∈ c.blocks, Nonempty (Law c.scale p d F)) :
    (K : ℝ)*d + action c.shells F ≤ (B : ℝ) := by
  simp only [Joint.check, Bool.and_eq_true, beq_iff_eq] at hc
  have h := combine c.blocks laws hc.2
  change (c.single : ℝ)*d + action c.pairs F ≤ (c.bound : ℝ) at h
  rw [hc.1.1.1.1.2, hc.1.1.1.2, action_congr hc.1.2 F] at h
  exact h

end
end C100a
