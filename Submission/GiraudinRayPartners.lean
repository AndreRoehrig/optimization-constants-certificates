/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.GiraudinTripleCount
import Submission.GiraudinProductMarginals

/-! Ray-partner counting.

For a box point `z`, the other box points on the ray of `z` through the origin whose
residue mod `h` is a fixed vector and whose residue mod `q` lies in a cap number at most
`2 * L`: the residues mod `q` of the ray points lie on a line through `0`, so a cap holds at
most two of them; inside one such class the third coordinate is fixed mod `h` and mod `q`,
hence mod `h * q`, and it runs over `[N, 2N)` with `N = L * (h * q)`.

Consequently every mixture of column laws with a common cap puts mass at most
`2 (L + 1) / (s L^3)` on any ray, and the pair-collision probability is at most
`32000 h^2 / (q^2 L^2)` once `q^2 ≤ 2000 (2h)^2 s`. -/
namespace Heilbronn.Giraudin

noncomputable section

open IntegerSampling OAI.Problem355
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace RayPartners

/-- Integer multipliers `k` for which `k • (x, y, t) / t` is integral. -/
def rayIdeal (t x y : ℤ) : Ideal ℤ where
  carrier := {k | t ∣ k * x ∧ t ∣ k * y}
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    exact ⟨by rw [add_mul]; exact dvd_add ha1 hb1, by rw [add_mul]; exact dvd_add ha2 hb2⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro c a ⟨ha1, ha2⟩
    refine ⟨?_, ?_⟩
    · rw [smul_eq_mul, mul_assoc]; exact dvd_mul_of_dvd_right ha1 c
    · rw [smul_eq_mul, mul_assoc]; exact dvd_mul_of_dvd_right ha2 c

/-- Integer points proportional to `(x, y, t)` are integer multiples of one integer vector. -/
theorem int_ray_direction (x y t : ℤ) (ht : t ≠ 0) :
    ∃ w : Fin 3 → ℤ, ∀ x' y' t' : ℤ, x' * t = x * t' → y' * t = y * t' →
      ∃ g : ℤ, x' = g * w 0 ∧ y' = g * w 1 ∧ t' = g * w 2 := by
  let I := rayIdeal t x y
  let δ := Submodule.IsPrincipal.generator I
  have hδ : δ ∈ I := Submodule.IsPrincipal.generator_mem I
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hδ
  refine ⟨![a, b, δ], ?_⟩
  intro x' y' t' hx hy
  have ht' : t' ∈ I := by
    refine ⟨⟨x', ?_⟩, ⟨y', ?_⟩⟩
    · rw [mul_comm t' x, ← hx, mul_comm]
    · rw [mul_comm t' y, ← hy, mul_comm]
  obtain ⟨g, hg⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).1 ht'
  rw [smul_eq_mul] at hg
  refine ⟨g, ?_, ?_, ?_⟩
  · apply mul_right_cancel₀ ht
    change x' * t = g * a * t
    rw [hx, hg]
    calc x * (g * δ) = g * (δ * x) := by ring
      _ = g * a * t := by rw [ha]; ring
  · apply mul_right_cancel₀ ht
    change y' * t = g * b * t
    rw [hy, hg]
    calc y * (g * δ) = g * (δ * y) := by ring
      _ = g * b * t := by rw [hb]; ring
  · simpa using hg

theorem third_pos {N : ℕ} (hN : 0 < N) (z : SampleBox N) : 0 < (z 2).val := by
  have hz : (N : ℤ) ≤ (z 2).val ∧ (z 2).val < (N : ℤ) + N := (z 2).property
  have : (0 : ℤ) < N := by exact_mod_cast hN
  omega

theorem third_bounds {N : ℕ} (z : SampleBox N) :
    (N : ℤ) ≤ (z 2).val ∧ (z 2).val < (N : ℤ) + N := (z 2).property

/-- Equal projections give the integer cross relations. -/
theorem project_eq_cross {N : ℕ} (hN : 0 < N) {z z' : SampleBox N}
    (he : project z' = project z) (i : Fin 3) :
    (z' i).val * (z 2).val = (z i).val * (z' 2).val := by
  have ht : ((z 2).val : ℝ) ≠ 0 := by exact_mod_cast (third_pos hN z).ne'
  have ht' : ((z' 2).val : ℝ) ≠ 0 := by exact_mod_cast (third_pos hN z').ne'
  simp only [IntegerSampling.project, OAI.Problem355.LiftCollisions.project,
    Prod.mk.injEq, div_eq_div_iff ht' ht] at he
  obtain ⟨h0, h1⟩ := he
  fin_cases i
  · exact_mod_cast h0
  · exact_mod_cast h1
  · simp [mul_comm]

/-- The points of one ray are integer multiples of one integer vector. -/
theorem ray_direction {N : ℕ} (hN : 0 < N) (z : SampleBox N) :
    ∃ w : Fin 3 → ℤ, ∀ z' : SampleBox N, project z' = project z →
      ∃ g : ℤ, ∀ i, (z' i).val = g * w i := by
  obtain ⟨w, hw⟩ := int_ray_direction (z 0).val (z 1).val (z 2).val (third_pos hN z).ne'
  refine ⟨w, fun z' he => ?_⟩
  obtain ⟨g, h0, h1, h2⟩ := hw (z' 0).val (z' 1).val (z' 2).val
    (project_eq_cross hN he 0) (project_eq_cross hN he 1)
  refine ⟨g, fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- A cap meets a line through the origin in at most two points. -/
theorem cap_line_card_le {F : Type*} [Field F]
    (V : Finset (Fin 3 → F)) (hV : AuxiliaryCap.IsCap (V : Set (Fin 3 → F)))
    (w : Fin 3 → F) (S : Finset (Fin 3 → F)) (hS : S ⊆ V)
    (hline : ∀ v ∈ S, ∃ c : F, v = c • w) : S.card ≤ 2 := by
  by_contra hlt
  have h3 : 2 < S.card := by omega
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 h3
  apply hV a (hS ha) b (hS hb) c (hS hc) hab hac hbc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨0, w, ?_⟩
  intro p hp
  have hpS : p ∈ S := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  obtain ⟨r, hr⟩ := hline p hpS
  exact ⟨r, by simp [hr]⟩

/-- Integers of one residue class mod `m` in a half-open interval of length `L * m`. -/
theorem card_le_of_modEq (m L : ℕ) (hm : 0 < m) (A : ℤ) (T : Finset ℤ)
    (hT : ∀ s ∈ T, A ≤ s ∧ s < A + (L : ℤ) * m)
    (hmod : ∀ s ∈ T, ∀ s' ∈ T, s ≡ s' [ZMOD m]) : T.card ≤ L := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  let f : ℤ → ℕ := fun s => ((s - A) / m).toNat
  have hmaps : ∀ s ∈ T, f s ∈ Finset.range L := by
    intro s hs
    obtain ⟨h1, h2⟩ := hT s hs
    rw [Finset.mem_range]
    have hlt : (s - A) / m < L := by
      rw [Int.ediv_lt_iff_lt_mul hm']
      linarith
    have hnn : 0 ≤ (s - A) / m := Int.ediv_nonneg (by linarith) hm'.le
    show ((s - A) / m).toNat < L
    omega
  have hinj : Set.InjOn f T := by
    intro s hs s' hs' hss
    obtain ⟨h1, _⟩ := hT s hs
    obtain ⟨h1', _⟩ := hT s' hs'
    have hnn : 0 ≤ (s - A) / m := Int.ediv_nonneg (by linarith) hm'.le
    have hnn' : 0 ≤ (s' - A) / m := Int.ediv_nonneg (by linarith) hm'.le
    have hq : (s - A) / m = (s' - A) / m := by
      have := hss
      simp only [f] at this
      omega
    have hr : (s - A) % m = (s' - A) % m := Int.ModEq.sub_right A (hmod s hs s' hs')
    have e1 := Int.emod_add_ediv_mul (s - A) m
    have e2 := Int.emod_add_ediv_mul (s' - A) m
    rw [hq, hr] at e1
    linarith
  calc T.card ≤ (Finset.range L).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = L := Finset.card_range L

private theorem ray_partner_card_le_aux {h q L N : ℕ} [Fact q.Prime] (hh : 0 < h) (hL : 0 < L)
    (hc : h.Coprime q) (hNdef : N = L * (h * q)) (z : SampleBox N) (a : Fin 3 → ZMod h)
    (V : Finset (Fin 3 → ZMod q)) (hV : AuxiliaryCap.IsCap (V : Set (Fin 3 → ZMod q))) :
    (Finset.univ.filter fun z' : SampleBox N =>
      project z' = project z ∧ residue h z' = a ∧ residue q z' ∈ V).card ≤ 2 * L := by
  have hq : 0 < q := (Fact.out : q.Prime).pos
  have hN : 0 < N := hNdef ▸ Nat.mul_pos hL (Nat.mul_pos hh hq)
  obtain ⟨w, hw⟩ := ray_direction hN z
  set R := Finset.univ.filter fun z' : SampleBox N =>
    project z' = project z ∧ residue h z' = a ∧ residue q z' ∈ V with hR
  have hmemR : ∀ z' ∈ R, project z' = project z ∧ residue h z' = a ∧ residue q z' ∈ V := by
    intro z' hz'
    exact (Finset.mem_filter.1 hz').2
  have himg : (R.image (residue q)).card ≤ 2 := by
    apply cap_line_card_le V hV (fun i => (w i : ZMod q))
    · intro v hv
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hv
      exact (hmemR z' hz').2.2
    · intro v hv
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨g, hg⟩ := hw z' (hmemR z' hz').1
      refine ⟨(g : ZMod q), ?_⟩
      funext i
      simp [IntegerSampling.residue, hg i]
  have hfib : ∀ v ∈ R.image (residue q),
      (R.filter fun z' => residue q z' = v).card ≤ L := by
    intro v _
    set Fv := R.filter fun z' => residue q z' = v
    have hmemF : ∀ z' ∈ Fv, (project z' = project z ∧ residue h z' = a ∧ residue q z' ∈ V) ∧
        residue q z' = v := by
      intro z' hz'
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz'
      exact ⟨hmemR z' h1, h2⟩
    let t : SampleBox N → ℤ := fun z' => (z' 2).val
    have hinj : Set.InjOn t Fv := by
      intro z' hz' z'' hz'' htt
      have hp : project z' = project z'' :=
        ((hmemF z' hz').1.1).trans ((hmemF z'' hz'').1.1).symm
      funext i
      apply Subtype.ext
      have hcross := project_eq_cross hN hp i
      have htt' : (z'' 2).val = (z' 2).val := htt.symm
      rw [htt'] at hcross
      exact mul_right_cancel₀ (third_pos hN z').ne' hcross
    have hcard : Fv.card = (Fv.image t).card := (Finset.card_image_of_injOn hinj).symm
    rw [hcard]
    apply card_le_of_modEq (h * q) L (Nat.mul_pos hh hq) (N : ℤ)
    · intro s hs
      obtain ⟨z', _, rfl⟩ := Finset.mem_image.1 hs
      have hb := third_bounds z'
      refine ⟨hb.1, ?_⟩
      have : ((L : ℤ) * ((h * q : ℕ) : ℤ)) = (N : ℤ) := by
        rw [hNdef]; push_cast; ring
      rw [this]
      exact hb.2
    · intro s hs s' hs'
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨z'', hz'', rfl⟩ := Finset.mem_image.1 hs'
      have hh' : ((t z' : ℤ) : ZMod h) = ((t z'' : ℤ) : ZMod h) := by
        have e1 := congrFun (hmemF z' hz').1.2.1 2
        have e2 := congrFun (hmemF z'' hz'').1.2.1 2
        simp only [IntegerSampling.residue] at e1 e2
        exact e1.trans e2.symm
      have hq' : ((t z' : ℤ) : ZMod q) = ((t z'' : ℤ) : ZMod q) := by
        have e1 := congrFun (hmemF z' hz').2 2
        have e2 := congrFun (hmemF z'' hz'').2 2
        simp only [IntegerSampling.residue] at e1 e2
        exact e1.trans e2.symm
      rw [ZMod.intCast_eq_intCast_iff] at hh' hq'
      have hcop : ((h : ℤ)).natAbs.Coprime ((q : ℤ)).natAbs := by
        simpa using hc
      have := (Int.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨hh', hq'⟩
      simpa using this
  calc R.card ≤ L * (R.image (residue q)).card := Finset.card_le_mul_card_image R L hfib
    _ ≤ L * 2 := Nat.mul_le_mul_left L himg
    _ = 2 * L := Nat.mul_comm _ _

/-- Generic ray-partner count (sharp form): at most `2 * L` points. -/
theorem ray_partner_card_le_two_mul {h q L : ℕ} [Fact q.Prime] (hh : 0 < h) (hL : 0 < L)
    (hc : h.Coprime q) (z : SampleBox (L * (h * q))) (a : Fin 3 → ZMod h)
    (V : Finset (Fin 3 → ZMod q)) (hV : AuxiliaryCap.IsCap (V : Set (Fin 3 → ZMod q))) :
    (Finset.univ.filter fun z' : SampleBox (L * (h * q)) =>
      project z' = project z ∧ residue h z' = a ∧ residue q z' ∈ V).card ≤ 2 * L :=
  ray_partner_card_le_aux hh hL hc rfl z a V hV

/-- Generic ray-partner count in the interface form `≤ 2 * (L + 1)`.  The linear form `ℓ`
and the unit hypothesis are not needed for this count (they are kept for interface
compatibility). -/
theorem ray_partner_card_le {h q L : ℕ} [Fact q.Prime] (hL : 0 < L) (hh : 0 < h)
    (hc : h.Coprime q) (z : SampleBox (L * (h * q))) (a : Fin 3 → ZMod h)
    (_ℓ : (Fin 3 → ZMod h) →ₗ[ZMod h] ZMod h) (_hℓ : IsUnit (_ℓ a))
    (V : Finset (Fin 3 → ZMod q)) (hV : AuxiliaryCap.IsCap (V : Set (Fin 3 → ZMod q))) :
    (Finset.univ.filter fun z' : SampleBox (L * (h * q)) =>
      project z' = project z ∧ residue h z' = a ∧ residue q z' ∈ V).card ≤ 2 * (L + 1) :=
  (ray_partner_card_le_two_mul hh hL hc z a V hV).trans (by omega)

/-- Ray mass of a mixture of column laws sharing one cap: at most `2 (L + 1) / (s L^3)`. -/
theorem ray_mixture_mass_le {I : Type*} [Fintype I] {h q L : ℕ} [Fact q.Prime]
    (hh : 0 < h) (hL : 0 < L) (hc : h.Coprime q)
    (w : I → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (a : I → Fin 3 → ZMod h) (V : Finset (Fin 3 → ZMod q))
    (hV : AuxiliaryCap.IsCap (V : Set (Fin 3 → ZMod q))) (s : ℕ)
    (z : SampleBox (L * (h * q))) :
    (∑ z' ∈ Finset.univ.filter (fun z' : SampleBox (L * (h * q)) => project z' = project z),
      ConditionalSamples.mixtureWeight w
        (fun i => columnLaw h q L (samplingShift (L * (h * q))) (a i) V s) z') ≤
      2 * ((L : ℝ) + 1) / ((s : ℝ) * (L : ℝ) ^ 3) := by
  set F := Finset.univ.filter (fun z' : SampleBox (L * (h * q)) => project z' = project z)
  set c : ℝ := 1 / ((s : ℝ) * (L : ℝ) ^ 3) with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hinner : ∀ i, (∑ z' ∈ F, columnLaw h q L (samplingShift (L * (h * q))) (a i) V s z') ≤
      2 * ((L : ℝ) + 1) * c := by
    intro i
    let P : SampleBox (L * (h * q)) → Prop := fun z' => residue h z' = a i ∧ residue q z' ∈ V
    have hcard : (F.filter P).card ≤ 2 * (L + 1) := by
      have hEq : F.filter P = Finset.univ.filter (fun z' : SampleBox (L * (h * q)) =>
          project z' = project z ∧ residue h z' = a i ∧ residue q z' ∈ V) := by
        ext z'
        simp [F, P]
      rw [hEq]
      exact (ray_partner_card_le_two_mul hh hL hc z (a i) V hV).trans (by omega)
    calc (∑ z' ∈ F, columnLaw h q L (samplingShift (L * (h * q))) (a i) V s z') =
          (∑ z' ∈ F.filter P, columnLaw h q L (samplingShift (L * (h * q))) (a i) V s z') +
          ∑ z' ∈ F.filter (fun z' => ¬ P z'),
            columnLaw h q L (samplingShift (L * (h * q))) (a i) V s z' :=
          (Finset.sum_filter_add_sum_filter_not F P _).symm
      _ = ∑ z' ∈ F.filter P, columnLaw h q L (samplingShift (L * (h * q))) (a i) V s z' := by
          rw [add_eq_left]
          apply Finset.sum_eq_zero
          intro z' hz'
          have hn : ¬ P z' := (Finset.mem_filter.1 hz').2
          unfold columnLaw LiftingProbability.conditionalColumnMass
          split_ifs with hp
          · exact absurd hp hn
          · rfl
      _ ≤ ∑ _z' ∈ F.filter P, c := by
          apply Finset.sum_le_sum
          intro z' _
          exact OAI.Problem355.IntegerSamplingPairs.conditionalColumnMass_le_size
            (residue h) (residue q) (a i) V s L z'
      _ = ((F.filter P).card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * (L + 1) : ℕ) : ℝ) * c := by
          apply mul_le_mul_of_nonneg_right _ hc0
          exact_mod_cast hcard
      _ = 2 * ((L : ℝ) + 1) * c := by push_cast; ring
  calc (∑ z' ∈ F, ConditionalSamples.mixtureWeight w
        (fun i => columnLaw h q L (samplingShift (L * (h * q))) (a i) V s) z') =
        ∑ i, w i * ∑ z' ∈ F, columnLaw h q L (samplingShift (L * (h * q))) (a i) V s z' := by
        unfold ConditionalSamples.mixtureWeight
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ ∑ i, w i * (2 * ((L : ℝ) + 1) * c) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hinner i) (hw0 i))
    _ = 2 * ((L : ℝ) + 1) * c := by rw [← Finset.sum_mul, hw, one_mul]
    _ = 2 * ((L : ℝ) + 1) / ((s : ℝ) * (L : ℝ) ^ 3) := by rw [hcdef]; ring

/-- A normalized law whose mass on every ray is at most `B` has pair-collision
probability at most `B`. -/
theorem finTwo_collision_le_of_ray_mass {N : ℕ} (μ : SampleBox N → ℝ)
    (hμ0 : ∀ z, 0 ≤ μ z) (hμ1 : ∑ z, μ z = 1) (B : ℝ)
    (hray : ∀ z : SampleBox N, (∑ z' ∈ Finset.univ.filter (fun z' : SampleBox N => project z' = project z),
      μ z') ≤ B) :
    (∑ x : Fin 2 → SampleBox N, ConditionalSamples.productWeight μ x *
      (if project (x 0) = project (x 1) then 1 else 0)) ≤ B := by
  calc (∑ x : Fin 2 → SampleBox N, ConditionalSamples.productWeight μ x *
        (if project (x 0) = project (x 1) then 1 else 0)) =
        ∑ y : SampleBox N × SampleBox N,
          μ y.1 * (if project y.2 = project y.1 then μ y.2 else 0) := by
        apply Fintype.sum_equiv (finTwoArrowEquiv (SampleBox N))
        intro x
        show (∏ i, μ (x i)) * (if project (x 0) = project (x 1) then 1 else 0) =
          μ (x 0) * (if project (x 1) = project (x 0) then μ (x 1) else 0)
        rw [Fin.prod_univ_two]
        by_cases hx : project (x 0) = project (x 1)
        · simp only [hx, ite_true]; ring
        · have hx' : ¬ project (x 1) = project (x 0) := fun h => hx h.symm
          simp only [hx, hx', ite_false]; ring
    _ = ∑ a : SampleBox N, μ a *
          ∑ b ∈ Finset.univ.filter (fun z' : SampleBox N => project z' = project a), μ b := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_filter, Finset.mul_sum]
    _ ≤ ∑ a : SampleBox N, μ a * B :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hray a) (hμ0 a))
    _ = B := by rw [← Finset.sum_mul, hμ1, one_mul]

/-- `2 (L + 1) / (s L^3) ≤ 32000 h^2 / (q^2 L^2)` from the slab-size lower bound. -/
theorem ray_mass_size_conversion (h q L s : ℕ) (hq : 0 < q) (hL : 0 < L) (hs : 0 < s)
    (hsize : q ^ 2 ≤ 2000 * (2 * h) ^ 2 * s) :
    2 * ((L : ℝ) + 1) / ((s : ℝ) * (L : ℝ) ^ 3) ≤
      32000 * (h : ℝ) ^ 2 / ((q : ℝ) ^ 2 * (L : ℝ) ^ 2) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hsizeR : (q : ℝ) ^ 2 ≤ 8000 * (h : ℝ) ^ 2 * (s : ℝ) := by
    have H : ((q ^ 2 : ℕ) : ℝ) ≤ ((2000 * (2 * h) ^ 2 * s : ℕ) : ℝ) :=
      Nat.cast_le.mpr hsize
    push_cast at H
    nlinarith [H]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hLL : 2 * ((L : ℝ) + 1) ≤ 4 * (L : ℝ) := by linarith
  calc 2 * ((L : ℝ) + 1) * ((q : ℝ) ^ 2 * (L : ℝ) ^ 2) =
        (2 * ((L : ℝ) + 1) * (L : ℝ) ^ 2) * (q : ℝ) ^ 2 := by ring
    _ ≤ (4 * (L : ℝ) * (L : ℝ) ^ 2) * (8000 * (h : ℝ) ^ 2 * (s : ℝ)) := by
        apply mul_le_mul _ hsizeR (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hLL (by positivity)
    _ = 32000 * (h : ℝ) ^ 2 * ((s : ℝ) * (L : ℝ) ^ 3) := by ring

end RayPartners

end

end Heilbronn.Giraudin

#print axioms Heilbronn.Giraudin.RayPartners.ray_partner_card_le_two_mul
#print axioms Heilbronn.Giraudin.RayPartners.ray_partner_card_le
#print axioms Heilbronn.Giraudin.RayPartners.ray_mixture_mass_le
#print axioms Heilbronn.Giraudin.RayPartners.finTwo_collision_le_of_ray_mass
#print axioms Heilbronn.Giraudin.RayPartners.ray_mass_size_conversion
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
