module

public import PerfectPowerGaps.Definitions

/-!
# The increasing sequence formulation

Relate the literal sequence of adjacent differences to the filter definition.
-/

@[expose] public section

open Filter

namespace PerfectPowerGaps

theorem powers_infinite : powers.Infinite := by
  apply Set.infinite_of_not_bddAbove
  intro h
  obtain ⟨M,hM⟩ := h
  obtain ⟨y,lt,hy⟩ := power_above M
  exact lt.not_ge (hM hy)

/-- Index the distinct perfect powers in increasing order, starting at index zero. -/
noncomputable def p : ℕ → ℕ := Nat.nth (fun x => x ∈ powers)

theorem strict_p : StrictMono p :=
  Nat.nth_strictMono (p := fun x => x ∈ powers) powers_infinite

theorem range_p : Set.range p = powers :=
  Nat.range_nth_of_infinite (p := fun x => x ∈ powers) powers_infinite

theorem mem_p (n : ℕ) : p n ∈ powers := by
  rw [← range_p]
  exact Set.mem_range_self n

theorem successor_p (n : ℕ) : nextPower (p n) = p (n+1) := by
  apply le_antisymm (next_le (strict_p (Nat.lt_succ_self n)) (mem_p (n+1)))
  have h := (next_spec (p n)).2
  rw [← range_p] at h
  obtain ⟨k,hk⟩ := h
  have lt := (next_spec (p n)).1
  rw [← hk] at lt ⊢
  exact strict_p.monotone (Nat.succ_le_of_lt (strict_p.lt_iff_lt.mp lt))

theorem map_p : map p atTop = alongPowers := by
  apply Filter.ext
  intro s
  change (∀ᶠ n : ℕ in atTop, p n ∈ s) ↔ (∀ᶠ x in alongPowers, x ∈ s)
  rw [alongPowers, eventually_inf_principal, eventually_atTop, eventually_atTop]
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨p n, ?_⟩
    intro x hx hp
    rw [← range_p] at hp
    obtain ⟨m,rfl⟩ := hp
    exact hn m (strict_p.le_iff_le.mp hx)
  · rintro ⟨x,hx⟩
    obtain ⟨y,lt,hy⟩ := power_above x
    rw [← range_p] at hy
    obtain ⟨n,rfl⟩ := hy
    exact ⟨n,fun m h => hx (p m) (lt.le.trans (strict_p.monotone h)) (mem_p m)⟩

theorem sequence_exponent :
    liminf (fun n : ℕ => Real.log ((p (n+1) - p n : ℕ) : ℝ) / Real.log (p n : ℝ))
      atTop = exponent := by
  have h : (fun n : ℕ => Real.log ((p (n+1) - p n : ℕ) : ℝ) / Real.log (p n : ℝ)) =
      score ∘ p := by
    funext n
    simp only [Function.comp_apply, score, gap, successor_p]
  rw [h, liminf_comp, map_p]
  rfl

end PerfectPowerGaps
