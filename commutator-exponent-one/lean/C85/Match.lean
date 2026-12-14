module

public import C85.Change
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
open Filter Topology Finset
namespace C85

theorem settle {Z : Type} (p : Z → Z) (f : Z → ℝ → ℝ) (C : ℝ)
    (h0 : ∀ z, |f z 0| ≤ C)
    (hl : ∀ z x y, |f z x - f z y| ≤ |x-y| / 2) :
    ∃ g : Z → ℝ, (∀ z, |g z| ≤ 2*C) ∧ ∀ z, g z = f z (g (p z)) := by
  let u : ℕ → Z → ℝ := Nat.rec (fun _ => 0) (fun _ v z => f z (v (p z)))
  have hu (n : ℕ) (z : Z) :
      dist (u n z) (u (n+1) z) ≤ C * (1/2:ℝ)^n := by
    rw [Real.dist_eq]
    induction n generalizing z with
    | zero =>
      change |0 - f z 0| ≤ _
      simpa using h0 z
    | succ n ih =>
      refine (hl z (u n (p z)) (u (n+1) (p z))).trans ?_
      rw [pow_succ]
      linarith [ih (p z)]
  have ex (z : Z) : ∃ a : ℝ, Tendsto (fun n => u n z) atTop (𝓝 a) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/2) C
      (by norm_num) (fun n => hu n z))
  choose g hg using ex
  refine ⟨g, fun z => ?_, fun z => ?_⟩
  · have h := dist_le_of_le_geometric_of_tendsto₀ (1/2) C (by norm_num)
      (fun n => hu n z) (hg z)
    change dist (0:ℝ) (g z) ≤ _ at h
    rw [Real.dist_eq,zero_sub,abs_neg] at h
    norm_num at h
    linarith
  · have hc : LipschitzWith 1 (f z) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [Real.dist_eq,NNReal.coe_one,one_mul]
      linarith [hl z x y, abs_nonneg (x-y)]
    exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (hg z))
      (hc.continuous.continuousAt.tendsto.comp (hg (p z)))

variable {M K : ℕ}

def sig (b : Bool) : ℝ := if b then -1 else 1

abbrev Vertex := Bool × ℕ
structure Net (M K : ℕ) where
  idx : Slot M K × ℕ ≃ ℕ

namespace Net
variable (P : Net M K)

def parent (z : Vertex) : Vertex := (!z.1, (P.idx.symm z.2).2)
def pos (z : Vertex) : Slot M K := (P.idx.symm z.2).1

def site (b : Bool) : ℕ × Node M K ≃ Vertex where
  toFun
    | (n,none) => (b,n)
    | (n,some x) => (!b,P.idx (x,n))
  invFun z := if z.1 = b then (z.2,none)
    else ((P.idx.symm z.2).2,some (P.idx.symm z.2).1)
  left_inv := by
    rintro ⟨n, _|x⟩ <;> cases b <;> simp
  right_inv := by
    rintro ⟨a,n⟩
    cases a <;> cases b <;> simp

def mag (s : Slot M K) : ℝ := 2*((s.2.val:ℝ)+1) + (s.1.val:ℝ) / M

theorem mag_mem (s : Slot M K) :
    2*((s.2.val:ℝ)+1) ≤ mag s ∧ mag s < 2*((s.2.val:ℝ)+1)+1 := by
  have h : (s.1.val:ℝ) < M := by exact_mod_cast s.1.isLt
  have hm : (0:ℝ) < M := lt_of_le_of_lt (by positivity) h
  unfold mag
  exact ⟨le_add_of_nonneg_right (by positivity), add_lt_add_right ((div_lt_one hm).mpr h) _⟩

theorem mag_bounds (s : Slot M K) : 2 ≤ mag s ∧ mag s ≤ 2*(K:ℝ)+2 := by
  have h : (s.2.val:ℝ)+1 ≤ K := by exact_mod_cast s.2.isLt
  have he := mag_mem s
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) s.2.val]

theorem mag_sep (s z : Slot M K) (h : s.2.val ≠ z.2.val) :
    1 ≤ |mag s - mag z| := by
  have a := mag_mem s
  have b := mag_mem z
  rcases lt_or_gt_of_ne h with hh|hh
  · have : (s.2.val:ℝ)+1 ≤ z.2.val := by exact_mod_cast hh
    linarith [neg_le_abs (mag s - mag z)]
  · have : (z.2.val:ℝ)+1 ≤ s.2.val := by exact_mod_cast hh
    linarith [le_abs_self (mag s - mag z)]

theorem mag_inj : Function.Injective (@mag M K) := by
  intro s z e
  have h : s.2.val = z.2.val := by
    by_contra hn
    have hh := mag_sep s z hn
    norm_num [e] at hh
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt s.1.isLt))
  have he : (s.1.val:ℝ) / M = (z.1.val:ℝ) / M := by
    unfold mag at e
    rw [h] at e
    exact add_left_cancel e
  exact Prod.ext (Fin.ext (by exact_mod_cast (div_left_inj₀ hm).mp he)) (Fin.ext h)

def localA (s : Slot M K) (b : Bool) : Node M K → ℝ
  | none => sig b * mag s
  | some i => -sig b * mag i

def chartAt (s : Slot M K) (b : Bool) : Chart M K where
  a := localA s b
  inj := by
    have e (i : Slot M K) : localA s b none ≠ localA s b (some i) := by
      cases b <;> simp [localA,sig] <;> linarith [(mag_bounds s).1,(mag_bounds i).1]
    rintro (_|i) (_|j) h
    · rfl
    · exact (e _ h).elim
    · exact (e _ h.symm).elim
    · have hh : mag i = mag j := by cases b <;> simpa [localA,sig] using h
      rw [mag_inj hh]
  sep := by
    have e (i : Slot M K) : 1 ≤ |localA s b none - localA s b (some i)| := by
      cases b <;> simp [localA,sig] <;> rw [le_abs] <;>
        first | left; linarith [(mag_bounds s).1,(mag_bounds i).1]
              | right; linarith [(mag_bounds s).1,(mag_bounds i).1]
    rintro (_|i) (_|j) h
    · contradiction
    · rw [abs_sub_comm]; exact e j
    · exact e i
    · have hh := mag_sep j i (by simp [ht] at h; exact Ne.symm h)
      cases b
      · simp [localA,sig]; rw [show -mag j + mag i = mag i - mag j by ring, abs_sub_comm]; exact hh
      · simpa [localA,sig] using hh
  size := by
    have he (i : Slot M K) : |mag i| ≤ 2*(K:ℝ)+2 :=
      (abs_of_pos (by linarith [(mag_bounds i).1])).le.trans (mag_bounds i).2
    rintro (_|i) <;> cases b <;> simp [localA,sig] <;> exact he _

def chart (z : Vertex) := chartAt (P.pos z) z.1
def label (z : Vertex) : ℝ := sig z.1 * mag (P.pos z)

theorem at_site (b : Bool) (n : ℕ) (x : Node M K) :
    P.label (P.site b (n,x)) = (P.chart (b,n)).a x := by
  cases x with
  | none => rfl
  | some s => cases b <;> simp [label, site, pos, chart, chartAt, localA, sig]

end Net
end C85
