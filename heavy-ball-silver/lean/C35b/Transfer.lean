import C35b.Track
import C35b.Huber
noncomputable section
namespace C35b.Bend
open Selection Finset
variable {d : ℕ} {i j : Fin d} {S : List Step} {e a U W L z M : ℝ} {l k t : ℕ}

theorem handoff {P : Chain d i} {Q : Chain d j} {b : Arc S l e a U W} {A : Link e}
    (extn : Extension P Q A) (hw : A.W = W) (ht : Tracks Q b A i t)
    (hu : b.u t = e) (hv : b.w t = 1) (hk : 2/e < eta S (t+1)) :
    ∃ a' z' : ℝ, Entry Q S (t+1) e (2*A.r*A.W) a' z' ∧ eta S (t+1)*A.r ≤ z' := by
  have hd := A.hr
  have he := A.small.1
  have hopt := b.opt t
  rw [hu,hv] at hopt
  have hq := (hopt.identity (target_allowed A.small)).2
  have hg := (ht.matching hw).2
  rw [hq,mul_one] at hg
  let V := Q.V S (t+1) j
  have hvel : eta S (t+1)*A.r ≤ V := by
    unfold V
    rw [Q.kick,extn.g₂,hg]
    linarith [mul_nonneg (beta_pos S (t+1)) (Q.forward S t)]
  have hn := (div_lt_iff₀ he).mp hk
  have hbig : 2*A.r < V*e := by
    linarith [mul_lt_mul_of_pos_right hn hd,mul_le_mul_of_nonneg_right hvel he.le]
  have hV := pos_of_mul_pos_left (lt_trans (by positivity : 0 < 2*A.r) hbig) he.le
  have hpre : Q.X S t j = 2*A.r*A.W-2*A.r := by rw [ht.w,hv,hw]; ring
  refine ⟨2*A.r/V,V,⟨hV,mul_nonneg (by positivity) (zero_le_one.trans A.hW),
    by positivity, (div_le_iff₀' hV).mpr hbig.le,?_,?_,?_,?_⟩, hvel⟩
  · intro k hk'
    exact (Q.mono S (show k ≤ t by omega)).trans (by change Q.X S t j ≤ _; linarith)
  · rw [Q.drift,hpre,sub_mul,div_mul_cancel₀ _ hV.ne']
    unfold V; ring
  · simp [V]
  · intro y hy
    rw [extn.g₂,A.off _ hy]

def Ready (S : List Step) (e : ℝ) (l : ℕ) (M : ℝ) : Prop :=
  ∃ (i : Fin (S.length+1)) (P : Chain (S.length+1) i) (L a z : ℝ),
    i.val = l ∧ Entry P S l e L a z ∧ M ≤ mult S l * z ∧
    ∀ j, i < j → P.x j = 0 ∧ ∀ x, P.g x j = 0

def emptyChain (i : Fin d) : Chain d i where
  x := basis i 1
  start := by simp
  f _ := 0
  g _ := 0
  reserve := by intro x y; simp
  zero := rfl
  nonneg _ := le_rfl
  push _ := le_rfl

theorem begin_chain (he : Small e) (S : List Step) : Ready S e 0 1 := by
  let i : Fin (S.length+1) := 0
  refine ⟨i,emptyChain i,0,0,1,rfl,⟨zero_lt_one,le_rfl,le_rfl,he.1.le,?_,?_,?_,?_⟩,?_,?_⟩
  · intro t ht; omega
  · simp [Chain.X,iterateHB,emptyChain]
  · simp [Chain.V,iterateHB,emptyChain]
  · intro y _; rfl
  · simp [mult]
  · intro j hj
    exact ⟨basis_other hj.ne' _,fun _ => rfl⟩

theorem Ready.next (h : Ready S e l M) (he : Small e) (hs : l = 0 ∨ 2/e < eta S l)
    (hl : l < k) (hk : k ≤ S.length) (hc : 2/e < eta S k) :
    Ready S e k (M * (rewards e S k / loss e) /
      seg (prices (overhead e) S) (rewards e S) l k) := by
  cases k with
  | zero => omega
  | succ t =>
    obtain ⟨i,P,L,a,z,hi,hP,hM,hf⟩ := h
    let j : Fin (S.length+1) := ⟨t+1,by omega⟩
    have hij : i < j := show i.val < t+1 by omega
    obtain ⟨hx,hg⟩ := hf j hij
    obtain ⟨U,W,b,hU,hW,hu,hw,hpos,hcost⟩ := priced he (show l ≤ t by omega)
      (show t ≤ S.length by omega) hP.lo hP.hi hs
    let A : Link e := ⟨he,L,W,z/(2*U),hP.Lpos,hW,div_pos hP.zpos (by positivity)⟩
    let Q := attach P j hij.ne hg A
    have hext : Extension P Q A := extend P j hij.ne hg A
    have hfit : 2*A.r*U = z := by change 2*(z/(2*U))*U = z; field_simp
    have hentry : Entry P S l e A.L a (2*A.r*U) := by rw [hfit]; exact hP
    have htrack := track (b := b) hentry hext rfl hx hg (by omega) hpos
    obtain ⟨a',z',hen,hz'⟩ := handoff hext rfl htrack hu hw hc
    refine ⟨j,Q,_,a',z',rfl,hen,?_,?_⟩
    · let g := prices (overhead e) S
      let a₀ := rewards e S
      have hn : 0 < seg g a₀ l (t+1) :=
        seg_pos (fun i => zero_lt_one.trans_le (prices_one ((charge_le he).trans
          (overhead_ge he)) S i)) (rewards_nn e S) hl
      have hb := loss_pos he
      have hr := A.hr
      have hz : M ≤ A.r * (loss e * seg g a₀ l (t+1)) := by
        refine hM.trans ?_
        linarith [mul_le_mul_of_nonneg_left hcost hr.le,congrArg (fun x => mult S l * x) hfit]
      have hmv : mult S (t+1) = weight S (t+1) := by simp [mult]
      rw [hmv]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hz' (weight_pos S (t+1)))
      rw [← mul_div_assoc,div_div,div_le_iff₀ (mul_pos hb hn)]
      have hrew : rewards e S (t+1) = weight S (t+1) * eta S (t+1) :=
        ite_eq_left hc
      rw [hrew]
      exact (mul_le_mul_of_nonneg_right hz (mul_nonneg (weight_pos _ _) (eta_pos _ _))).trans
        (le_of_eq (by unfold g a₀; ring))
    · intro k hj
      obtain ⟨hx',hg'⟩ := hf k (hij.trans hj)
      exact ⟨hext.same.symm ▸ hx',fun x => (hext.rest k (hij.trans hj).ne hj.ne x).trans (hg' x)⟩

theorem Ready.close (h : Ready S e l M) (he : Small e) (hs : l = 0 ∨ 2/e < eta S l)
    (hl : l ≤ S.length) (hM : 0 ≤ M) :
    factor e * M^2 ≤ worst S *
      seg (prices (overhead e) S) (rewards e S) l (S.length+1) := by
  obtain ⟨i,P,L,a,z,hi,hP,hm,_⟩ := h
  have hd := one_sub he
  have h1 : (1-e)*M ≤ P.X S l i-L+(weight S l -1)*P.V S l i := by
    have hp := mult_ge S hl
    have hz := hP.zpos
    have ht : (1-e)*M ≤ (mult S l-a)*z := by
      have hq : (1-e)*mult S l ≤ mult S l-a := by
        linarith [le_mul_of_one_le_right he.1.le hp,hP.hi]
      linarith [mul_le_mul_of_nonneg_left hm hd.le,mul_le_mul_of_nonneg_right hq hz.le]
    rw [hP.x,hP.v]
    unfold mult at ht
    split <;> split at ht <;> first | contradiction | linarith
  have hf := P.finish hl hP.Lpos hP.before (mul_nonneg hd.le hM) h1
  have hc : 1 ≤ overhead e * mult S l :=
    one_le_mul_of_one_le_of_one_le ((charge_le he).trans (overhead_ge he)) (mult_ge S hl)
  have hs' := price_interval he S hs hl
  have hw := mul_le_mul_of_nonneg_left
    ((add_le_add hc (le_refl (expense S l S.length))).trans hs') (worst_nonneg S)
  unfold factor
  linarith

end C35b.Bend
