import C35b.Retention
/- The exact linear response of one coordinate to a stream of gradient components. -/
noncomputable section
namespace C35b
open Finset
variable {S : List Step} {l i j t : ℕ}

def spanW (S : List Step) (i t : ℕ) := ∑ k ∈ Icc i t, retain S i k

theorem spanW_pos (S : List Step) (i t) : 0 ≤ spanW S i t := sum_nonneg fun _ _ => retain_pos ..
@[simp] theorem spanW_self (S : List Step) (i) : spanW S i i = 1 := by simp [spanW]
theorem spanW_ge (S : List Step) (hi : i ≤ t) : 1 ≤ spanW S i t := by
  have h := single_le_sum (f := retain S i) (fun j _ => retain_pos S i j)
    (mem_Icc.mpr ⟨le_refl i,hi⟩)
  rwa [retain_self] at h

theorem spanW_le (S : List Step) (i : ℕ) (ht : t ≤ S.length) : spanW S i t ≤ weight S i := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk; simp at hk ⊢; omega
  · exact fun k _ _ => retain_pos S i k

theorem spanW_split (S : List Step) (hi : l ≤ i) (ht : i ≤ t) :
    spanW S l t = ∑ k ∈ Ico l i, retain S l k + retain S l i * spanW S i t := by
  have hs : Icc l t = Ico l i ∪ Icc i t := by ext; simp; omega
  have hd : Disjoint (Ico l i) (Icc i t) := by rw [disjoint_left]; intro k; simp; omega
  unfold spanW
  rw [hs,sum_union hd,mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun k hk => (retain_mul S hi (mem_Icc.mp hk).1).symm)

def mult (S : List Step) (l : ℕ) : ℝ := if l = 0 then 1 else weight S l
def reach (S : List Step) (l t : ℕ) : ℝ := if l = 0 then 1 else spanW S l t
def loadW (S : List Step) (t i : ℕ) : ℝ := eta S i * spanW S i t
def charge (S : List Step) (l t : ℕ) := ∑ i ∈ Ioc l t, loadW S t i
def expense (S : List Step) (l t : ℕ) := ∑ i ∈ Ioc l t, force S i

theorem reach_ge (S : List Step) (ht : l ≤ t) : 1 ≤ reach S l t := by
  unfold reach; split; exact le_rfl; exact spanW_ge S ht

theorem mult_ge (S : List Step) (hl : l ≤ S.length) : 1 ≤ mult S l := by
  unfold mult; split; exact le_rfl; exact weight_ge S hl

theorem loadW_pos (S : List Step) (t i : ℕ) : 0 ≤ loadW S t i :=
  mul_nonneg (eta_pos S i) (spanW_pos S i t)

theorem charge_pos (S : List Step) (l t : ℕ) : 0 ≤ charge S l t :=
  sum_nonneg fun i _ => loadW_pos S t i

theorem expense_pos (S : List Step) (l t : ℕ) : 0 ≤ expense S l t :=
  sum_nonneg fun i _ => force_pos S i

theorem charge_compare (S : List Step) (ht : t ≤ S.length) (l : ℕ) :
    mult S l * charge S l t ≤ reach S l t * expense S l t := by
  unfold charge expense
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hli,hit⟩ := mem_Ioc.mp hi
  have he : mult S l * spanW S i t ≤ reach S l t * weight S i := by
    unfold mult reach
    split
    · simpa using spanW_le S i ht
    · rw [weight_split S hli.le (hit.trans ht),spanW_split S hli.le hit]
      have hx : 0 ≤ ∑ k ∈ Ico l i, retain S l k := sum_nonneg fun _ _ => retain_pos ..
      linarith [mul_le_mul_of_nonneg_left (spanW_le S i ht) hx]
  unfold loadW force
  linarith [mul_le_mul_of_nonneg_right he (eta_pos S i)]

structure Motion (S : List Step) (l : ℕ) (F x v : ℕ → ℝ) : Prop where
  kick : ∀ t, l ≤ t → v (t+1) = beta S (t+1) * v t - eta S (t+1) * F t
  drift : ∀ t, l ≤ t → x (t+1) = x t + v (t+1)

variable {F x v : ℕ → ℝ}

theorem retain_succ (S : List Step) (hi : i ≤ t) :
    retain S i (t+1) = retain S i t * beta S (t+1) := by
  rw [← retain_mul S hi (Nat.le_succ t)]
  have he : Ioc t (t+1) = {t+1} := by ext; simp
  simp [retain,he]

theorem spanW_succ (S : List Step) (hi : i ≤ t) :
    spanW S i (t+1) = spanW S i t + retain S i (t+1) := by
  have he : Icc i (t+1) = insert (t+1) (Icc i t) := by ext; simp; omega
  unfold spanW
  rw [he,sum_insert (by simp),add_comm]

theorem sum_step (h : l ≤ t) (f : ℕ → ℝ) :
    ∑ i ∈ Ioc l (t+1), f i = (∑ i ∈ Ioc l t, f i) + f (t+1) := by
  have he : Ioc l (t+1) = insert (t+1) (Ioc l t) := by ext; simp; omega
  rw [he,sum_insert (by simp),add_comm]

theorem Motion.vel (h : Motion S l F x v) (ht : l ≤ t) :
    v t = retain S l t * v l - ∑ i ∈ Ioc l t, eta S i * retain S i t * F (i-1) := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [h.kick t ht,ih,retain_succ S ht,sum_step ht,retain_self,Nat.add_sub_cancel]
    have hh : (∑ i ∈ Ioc l t, eta S i * retain S i (t+1) * F (i-1)) =
        beta S (t+1) * ∑ i ∈ Ioc l t, eta S i * retain S i t * F (i-1) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [retain_succ S (mem_Ioc.mp hi).2]; ring
    rw [hh]; ring

theorem Motion.pos (h : Motion S l F x v) (ht : l ≤ t) :
    x t = x l + (spanW S l t - 1) * v l - ∑ i ∈ Ioc l t, loadW S t i * F (i-1) := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [h.drift t ht, ih,h.vel (Nat.le_succ_of_le ht),spanW_succ S ht, sum_step ht,sum_step ht,
      retain_self]
    have hh : (∑ i ∈ Ioc l t, loadW S (t+1) i * F (i-1)) =
        (∑ i ∈ Ioc l t, loadW S t i * F (i-1)) +
          ∑ i ∈ Ioc l t, eta S i * retain S i (t+1) * F (i-1) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      unfold loadW
      rw [spanW_succ S (mem_Ioc.mp hi).2]; ring
    rw [hh,loadW,spanW_self]; ring

end C35b
