import C89d.Objectives
import C89d.Minimum

/-! Identifying the ordered injective density with the catalogue's count
of monochromatic seven-element sets. -/
namespace C89d.SetCount
open scoped BigOperators
open Flag
noncomputable section

abbrev Sets (n : ℕ) := {s : Finset (Fin n) // s.card = 7}
abbrev Orders := Equiv.Perm (Fin 7)

def enumeration {n : ℕ} (s : Sets n) : Fin 7 ≃ ↥s.val :=
  (Fintype.equivFinOfCardEq (by simpa using s.property)).symm

def arrange {n : ℕ} (a : Sets n × Orders) : InjectiveTuples n :=
  ⟨fun i => (enumeration a.1 (a.2 i)).val,
   Subtype.val_injective.comp ((enumeration a.1).injective.comp a.2.injective)⟩

theorem mem_iff {n : ℕ} (a : Sets n × Orders) (x : Fin n) :
    x ∈ a.1.val ↔ ∃ i, (arrange a).val i = x := by
  constructor
  · intro hx
    exact ⟨a.2.symm ((enumeration a.1).symm ⟨x,hx⟩), by simp [arrange]⟩
  · rintro ⟨i,rfl⟩
    exact (enumeration a.1 (a.2 i)).property

def allTuples (n : ℕ) : Sets n × Orders ≃ InjectiveTuples n := Equiv.ofBijective arrange ⟨by
  rintro ⟨s,p⟩ ⟨t,q⟩ h
  have he : s = t := by
    apply Subtype.ext; ext x
    calc
      x ∈ s.val ↔ ∃ i, (arrange (s,p)).val i = x := mem_iff (s,p) x
      _ ↔ ∃ i, (arrange (t,q)).val i = x := by rw [h]
      _ ↔ x ∈ t.val := (mem_iff (t,q) x).symm
  subst t
  refine Prod.ext rfl (Equiv.ext fun i => (enumeration s).injective (Subtype.ext ?_))
  exact congrArg (fun v : InjectiveTuples n => v.val i) h, by
  intro v
  let s : Sets n := ⟨Finset.univ.image v.val, by simp [Finset.card_image_of_injective _ v.property]⟩
  let f (i : Fin 7) : ↥s.val := ⟨v.val i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have hi : Function.Injective f := fun _ _ h => v.property (congrArg Subtype.val h)
  have ho : Function.Surjective f := by
    rintro ⟨x,hx⟩
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
    exact ⟨i,Subtype.ext hi⟩
  let e := Equiv.ofBijective f ⟨hi,ho⟩
  refine ⟨(s,e.trans (enumeration s).symm),Subtype.ext (funext fun i => ?_)⟩
  simp [arrange,e,f]⟩

def OneColour {n : ℕ} (c : Fin n → Fin n → Bool) (s : Sets n) : Prop :=
  ∀ x ∈ s.val, ∀ y ∈ s.val, x ≠ y → c x y = true

instance {n : ℕ} (c : Fin n → Fin n → Bool) (s : Sets n) : Decidable (OneColour c s) :=
  Classical.propDecidable _

theorem tag_iff {k : ℕ} (G : Cover.Graph k) (hs : ∀ i j, G i j = G j i) :
    tag k G = true ↔ ∀ i j, i ≠ j → G i j = true := by
  induction k with
  | zero => simp [tag]
  | succ n ih =>
    have ht : ∀ i j, restrict G Fin.succ i j = restrict G Fin.succ j i := fun i j => hs i.succ j.succ
    rw [tag,Bool.and_eq_true,List.all_eq_true,ih _ ht]
    constructor
    · rintro ⟨a,b⟩ i j
      induction i using Fin.cases <;> induction j using Fin.cases
      · simp
      · intro _; exact a _ (by simp)
      · intro _; rw [hs]; exact a _ (by simp)
      · intro h; exact b _ _ (fun he => h (congrArg Fin.succ he))
    · intro h
      exact ⟨fun j _ => h _ _ (Ne.symm (Fin.succ_ne_zero j)),
        fun i j hij => h i.succ j.succ (Fin.succ_inj.ne.mpr hij)⟩

theorem tuple_clique {n : ℕ} (c : Fin n → Fin n → Bool) (hs : ∀ i j, c i j = c j i)
    (a : Sets n × Orders) : cliqueKernel (colour c) 7 (arrange a).val =
      (if OneColour c a.1 then 1 else 0) := by
  classical
  let v := (arrange a).val
  have htag : tag 7 (host c v) = true ↔ OneColour c a.1 := by
    rw [tag_iff _ (host_simple hs v).2]
    constructor
    · intro h x hx y hy hne
      obtain ⟨i,rfl⟩ := (mem_iff a x).mp hx
      obtain ⟨j,rfl⟩ := (mem_iff a y).mp hy
      have hh : i ≠ j := fun eq => hne (congrArg v eq)
      simpa [host,hh,v] using h i j hh
    · intro h i j hij
      have hne := (arrange a).property.ne hij
      simpa [host,hij,v] using h (v i) ((mem_iff a _).mpr ⟨i,rfl⟩)
        (v j) ((mem_iff a _).mpr ⟨j,rfl⟩) hne
  rw [← tag_kernel]
  change (yes (tag 7 (host c v)) : ℝ) = _
  by_cases h : OneColour c a.1
  · simp [h,htag.mpr h,yes]
  · simp [h,Bool.eq_false_iff.mpr (fun e => h (htag.mp e)),yes]

theorem bothImpossible {n : ℕ} (c : Fin n → Fin n → Bool) (s : Sets n) :
    ¬(OneColour c s ∧ OneColour (neg c) s) := by
  rintro ⟨h,k⟩
  let a : Sets n × Orders := (s,Equiv.refl _)
  let v := (arrange a).val
  have x : v 0 ∈ s.val := (mem_iff a _).mpr ⟨0,rfl⟩
  have y : v 1 ∈ s.val := (mem_iff a _).mpr ⟨1,rfl⟩
  have z : v 0 ≠ v 1 := (arrange a).property.ne (by decide)
  have hh := h _ x _ y z
  have kk := k _ x _ y z
  simp [neg,hh] at kk

def count {n : ℕ} (c : Fin n → Fin n → Bool) : ℕ := by
  classical exact (Finset.univ.filter (fun s : Sets n => OneColour c s ∨ OneColour (neg c) s)).card

theorem count_density {n : ℕ} (hn : 7 ≤ n) (G : SimpleGraph (Fin n))
    (c : Fin n → Fin n → Bool) (hs : ∀ i j, c i j = c j i) (hc : colour c = red G) :
    density G = (count c : ℝ) / n.choose 7 := by
  classical
  let P (s : Sets n) := OneColour c s ∨ OneColour (neg c) s
  have per (a : Sets n × Orders) : mono G (arrange a).val = (if P a.1 then 1 else 0) := by
    rw [mono,← hc,← colour_neg,tuple_clique c hs,tuple_clique (neg c) (neg_symm hs)]
    have h := bothImpossible c a.1
    by_cases r : OneColour c a.1 <;> by_cases b : OneColour (neg c) a.1 <;> simp_all [P]
  have num : (∑ v : InjectiveTuples n, mono G v.val) = (Nat.factorial 7:ℝ) * count c := by
    rw [← (allTuples n).sum_comp (fun v => mono G v.val)]
    change (∑ a : Sets n × Orders, mono G (arrange a).val) = _
    simp_rw [per]
    rw [Fintype.sum_prod_type]
    change (∑ s : Sets n, ∑ _ : Orders, (if P s then (1:ℝ) else 0)) = _
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
    rw [← Finset.mul_sum]
    congr 1
    simp [count, P, Finset.sum_boole]
  have nz : (n.choose 7 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  unfold density
  rw [num,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  field_simp

end
end C89d.SetCount
