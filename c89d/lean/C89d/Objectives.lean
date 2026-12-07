import C89d.Squares

namespace C89d.Flag
open scoped BigOperators
open Direct Cover
noncomputable section

def colour {V : Type*} (c : V → V → Bool) (x y : V) : ℝ := if c x y then 1 else 0
def yes (b : Bool) : ℤ := if b then 1 else 0

def tag : (k : Nat) → Graph k → Bool
  | 0,_ => true
  | k+1,G => (List.finRange k).all (fun i => G 0 i.succ) && tag k (restrict G Fin.succ)

theorem bool_product {n : Nat} (f : Fin n → Bool) :
    (if (List.finRange n).all f then (1 : ℝ) else 0) = ∏ i, (if f i then 1 else 0) := by
  classical
  by_cases h : ∀ i, f i = true
  · simp [h]
  · obtain ⟨j,hj⟩ := not_forall.mp h
    have h0 : f j = false := Bool.eq_false_iff.mpr hj
    have hprod : (∏ i, if f i then (1:ℝ) else 0) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (show (if f j then (1:ℝ) else 0) = 0 by simp [h0])
    simp [List.all_eq_true,h,hprod]

theorem tag_kernel {V : Type*} (c : V → V → Bool) (n : Nat) (v : Fin n → V) :
    (yes (tag n (host c v)) : ℝ) = cliqueKernel (colour c) n v := by
  induction n with
  | zero => simp [tag,yes,cliqueKernel]
  | succ n ih =>
    have ha (i : Fin n) : host c v 0 i.succ = c (v 0) (v i.succ) := by simp [host, Ne.symm (Fin.succ_ne_zero i)]
    have inj : Function.Injective (Fin.succ : Fin n → Fin (n+1)) := fun _ _ => Fin.succ_inj.mp
    simp only [tag,ha,host_restrict c v Fin.succ inj,cliqueKernel]
    have mult (a b : Bool) : (yes (a && b) : ℝ) = (if a then 1 else 0) * (yes b : ℝ) := by
      cases a <;> cases b <;> norm_num [yes]
    rw [mult,bool_product,ih]
    rfl

variable {V : Type*} [Fintype V]

theorem sample_constant (n : ℕ) (w : V → ℝ) (a : ℝ) :
    sample (n:=n) w (fun _ => a) = a * mass w^n := by
  simpa only [mul_one, sample_one] using sample_mul (n:=n) w a (fun _ => 1)

theorem tag_mean {k s : ℕ} (c : V → V → Bool) (w : V → ℝ) :
    sample w (fun v : Fin (k+s) → V =>
      (yes (tag k (restrict (host c v) (Fin.castAdd s))) : ℝ)) = mass w^s * clique (colour c) k w := by
  have inj : Function.Injective (Fin.castAdd s : Fin k → Fin (k+s)) := fun a b h => Fin.ext (congrArg (fun z : Fin (k+s) => z.val) h)
  simp_rw [host_restrict c _ _ inj,tag_kernel]
  rw [sample_split (r:=k) (s:=s)]
  have h (x : Fin k → V) (y : Fin s → V) : Fin.append x y ∘ Fin.castAdd s = x := by
    funext j; simp
  simp_rw [h,sample_constant]
  simp_rw [mul_comm _ (mass w^s)]
  rw [sample_mul,sample_clique]

def blue (k : Nat) (w : Word) : ℤ :=
  let mask : Nat := 2^(Hosts.tri k)-1
  yes (w.toNat &&& mask == mask)

theorem blue5_geometry (w : Word) :
    blue 5 w = yes (tag 5 (restrict (readWord w) (Fin.castAdd 3))) := by
  have hn (z : Word) : (z.toNat == 1023) = (z == (1023 : Word)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]; change z.toNat = (1023 : Word).toNat ↔ _; exact BitVec.toNat_inj
  change yes ((w &&& (1023 : Word)).toNat == 1023) = _
  rw [hn]
  apply congrArg yes
  change (w &&& (1023 : Word) == (1023 : Word)) = ((w.getLsbD 0 && (w.getLsbD 1 && (w.getLsbD 3 &&
    (w.getLsbD 6 && true)))) && ((w.getLsbD 2 && (w.getLsbD 4 && (w.getLsbD 7 && true))) &&
    ((w.getLsbD 5 && (w.getLsbD 8 && true)) && ((w.getLsbD 9 && true) && (true && true)))))
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,Bool.and_eq_true, and_true]
  bv_decide

theorem blue5_mean (c : V → V → Bool) (hs : ∀ i j, c i j = c j i) (w : V → ℝ) :
    sample w (fun v : Fin 8 → V => (blue 5 (pack (host c v)) : ℝ)) =
      mass w^3 * clique (colour c) 5 w := by
  simp_rw [blue5_geometry,read_pack (host_simple hs _)]
  exact tag_mean (k:=5) (s:=3) c w

theorem blue6_geometry (w : Word) :
    blue 6 w = yes (tag 6 (restrict (readWord w) (Fin.castAdd 2))) := by
  have hn (z : Word) : (z.toNat == 32767) = (z == (32767 : Word)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]; change z.toNat = (32767 : Word).toNat ↔ _; exact BitVec.toNat_inj
  change yes ((w &&& (32767 : Word)).toNat == 32767) = _
  rw [hn]
  apply congrArg yes
  change (w &&& (32767 : Word) == (32767 : Word)) = ((w.getLsbD 0 && (w.getLsbD 1 &&
    (w.getLsbD 3 && (w.getLsbD 6 && (w.getLsbD 10 && true))))) && ((w.getLsbD 2 && (w.getLsbD 4 &&
    (w.getLsbD 7 && (w.getLsbD 11 && true)))) && ((w.getLsbD 5 && (w.getLsbD 8 && (w.getLsbD 12 &&
    true))) && ((w.getLsbD 9 && (w.getLsbD 13 && true)) && ((w.getLsbD 14 && true) && (true &&
    true))))))
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,Bool.and_eq_true, and_true]
  bv_decide

theorem blue6_mean (c : V → V → Bool) (hs : ∀ i j, c i j = c j i) (w : V → ℝ) :
    sample w (fun v : Fin 8 → V => (blue 6 (pack (host c v)) : ℝ)) =
      mass w^2 * clique (colour c) 6 w := by
  simp_rw [blue6_geometry,read_pack (host_simple hs _)]
  exact tag_mean (k:=6) (s:=2) c w

theorem blue7_geometry (w : Word) :
    blue 7 w = yes (tag 7 (restrict (readWord w) (Fin.castAdd 1))) := by
  have hn (z : Word) : (z.toNat == 2097151) = (z == (2097151 : Word)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]; change z.toNat = (2097151 : Word).toNat ↔ _; exact BitVec.toNat_inj
  change yes ((w &&& (2097151 : Word)).toNat == 2097151) = _
  rw [hn]
  apply congrArg yes
  change (w &&& (2097151 : Word) == (2097151 : Word)) = ((w.getLsbD 0 && (w.getLsbD 1 &&
    (w.getLsbD 3 && (w.getLsbD 6 && (w.getLsbD 10 && (w.getLsbD 15 && true)))))) &&
    ((w.getLsbD 2 && (w.getLsbD 4 && (w.getLsbD 7 && (w.getLsbD 11 && (w.getLsbD 16 && true))))) &&
    ((w.getLsbD 5 && (w.getLsbD 8 && (w.getLsbD 12 && (w.getLsbD 17 && true)))) && ((w.getLsbD 9 &&
    (w.getLsbD 13 && (w.getLsbD 18 && true))) && ((w.getLsbD 14 && (w.getLsbD 19 && true)) &&
    ((w.getLsbD 20 && true) && (true && true)))))))
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,Bool.and_eq_true, and_true]
  bv_decide

theorem blue7_mean (c : V → V → Bool) (hs : ∀ i j, c i j = c j i) (w : V → ℝ) :
    sample w (fun v : Fin 8 → V => (blue 7 (pack (host c v)) : ℝ)) =
      mass w^1 * clique (colour c) 7 w := by
  simp_rw [blue7_geometry,read_pack (host_simple hs _)]
  exact tag_mean (k:=7) (s:=1) c w

def neg {U : Type*} (c : U → U → Bool) (x y : U) : Bool := !(c x y)

theorem neg_symm {U : Type*} {c : U → U → Bool} (hs : ∀ i j, c i j = c j i) :
    ∀ i j, neg c i j = neg c j i := fun i j => congrArg Bool.not (hs i j)

theorem pack_neg {U : Type*} {c : U → U → Bool} (hs : ∀ i j, c i j = c j i) (v : Fin 8 → U) :
    pack (host (neg c) v) = ~~~pack (host c v) := by
  have h : host (neg c) v = flip (host c v) := by
    funext i j; by_cases he : i = j <;> simp [host,flip,neg,he]
  rw [h, ← read_pack (host_simple hs v), flip_read, pack_read, pack_read]

theorem colour_neg {U : Type*} (c : U → U → Bool) : colour (neg c) = opposite (colour c) := by
  funext i j; cases h : c i j <;> norm_num [colour,neg,opposite,h]

end
end C89d.Flag
