import C89d.Projection

namespace C89d.Flag
open scoped BigOperators
open Cover Direct
noncomputable section

def channel (data : Data) (t : Fin 4) (w : Word) : ℤ :=
  term data[t.val]! (Hosts.tri (2*t.val)) (leftWord t.val w).toNat (rightWord t.val w).toNat

theorem squares_split (d : Data) (w : Word) :
    squares d w.toNat = channel d 0 w + channel d 1 w + channel d 2 w + channel d 3 w := by
  simp [squares,channel,leftWord,Hosts.tri,right0_value,right2_value,right4_value,right6_value]

theorem shared_root (t : Fin 4) (w : Word) :
    (leftWord t.val w).toNat % 2^(Hosts.tri (2*t.val)) =
      (rightWord t.val w).toNat % 2^(Hosts.tri (2*t.val)) := by
  let mask : Word := BitVec.ofNat 28 (2^(Hosts.tri (2*t.val))-1)
  have small : ∀ j : Fin 4, 2^(Hosts.tri (2*j.val))-1 < 2^28 := by native_decide
  have hb : leftWord t.val w &&& mask = rightWord t.val w &&& mask := by
    fin_cases t <;> simp [mask,leftWord,rightWord,Hosts.tri] <;> bv_decide
  have hm : mask.toNat = 2^(Hosts.tri (2*t.val))-1 := Nat.mod_eq_of_lt (small t)
  simpa only [BitVec.toNat_and,hm,Nat.and_two_pow_sub_one_eq_mod] using congrArg BitVec.toNat hb

variable {V : Type*} [Fintype V]

theorem channel_mean {r m : ℕ} (c : V → V → Bool) (hs : ∀ i j, c i j = c j i)
    {w : V → ℝ} (hw : Nonneg w) {d : Data} (valid : ValidData d) (t : Fin 4)
    (lp : ∀ G : Graph (r+(m+m)), Simple G →
      leftWord t.val (pack G) = pack (restrict G (firstTail r m)))
    (rp : ∀ G : Graph (r+(m+m)), Simple G →
      rightWord t.val (pack G) = pack (restrict G (secondTail r m))) :
    0 ≤ sample w (fun v : Fin (r+(m+m)) → V => (channel d t (pack (host c v)) : ℝ)) := by
  let fam := d[t.val]!
  let bits := Hosts.tri (2*t.val)
  let φ (b : Fin fam.size) (a : Fin (fam[b.val]!).rank) (H : Graph (r+m)) :=
    feature fam bits b a (pack H).toNat
  have expand (v : Fin (r+(m+m)) → V) : channel d t (pack (host c v)) =
      ∑ b : Fin fam.size, ∑ a : Fin (fam[b.val]!).rank,
        φ b a (restrict (host c v) (firstTail r m)) * φ b a (restrict (host c v) (secondTail r m)) := by
    have hg := host_simple hs v
    have h := term_gram (valid t).1 (valid t).2 (shared_root t (pack (host c v)))
    dsimp only [channel,φ,fam,bits]
    rw [← lp _ hg, ← rp _ hg]; exact h
  simp_rw [expand]
  simp only [Int.cast_sum,sample_sum]
  apply Finset.sum_nonneg
  intro b _
  exact Finset.sum_nonneg fun a _ => square_mean c hw (φ b a)

theorem squares_mean (c : V → V → Bool) (hs : ∀ i j, c i j = c j i)
    {w : V → ℝ} (hw : Nonneg w) {d : Data} (valid : ValidData d) :
    0 ≤ sample w (fun v : Fin 8 → V => (squares d (pack (host c v)).toNat : ℝ)) := by
  simp only [squares_split, Int.cast_add,sample_add]
  have h0 := channel_mean (r:=0) (m:=4) c hs hw valid 0
    (fun G h => by simpa only [read_pack h] using left0_geometry (pack G))
    (fun G h => by simpa only [read_pack h] using right0_geometry (pack G))
  have h1 := channel_mean (r:=2) (m:=3) c hs hw valid 1
    (fun G h => by simpa only [read_pack h] using left2_geometry (pack G))
    (fun G h => by simpa only [read_pack h] using right2_geometry (pack G))
  have h2 := channel_mean (r:=4) (m:=2) c hs hw valid 2
    (fun G h => by simpa only [read_pack h] using left4_geometry (pack G))
    (fun G h => by simpa only [read_pack h] using right4_geometry (pack G))
  have h3 := channel_mean (r:=6) (m:=1) c hs hw valid 3
    (fun G h => by simpa only [read_pack h] using left6_geometry (pack G))
    (fun G h => by simpa only [read_pack h] using right6_geometry (pack G))
  exact add_nonneg (add_nonneg (add_nonneg h0 h1) h2) h3

end
end C89d.Flag
