module
public import New617.Rank
public import New617.Table1
public import New617.Table2
public import New617.Table3
public import New617.Table4
public import New617.Table5
public import New617.Table6
public import New617.Table7
public import New617.Table8
public import New617.Table9
public import New617.Table10
public import New617.Table11
public import New617.Table12
public import New617.Table13
public import New617.Table14
public import New617.Table15
public import New617.Table16
public import New617.Table17
public import New617.Table18

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace CaseA
set_option maxHeartbeats 4500000 in
theorem seed_exists {V : Type*} (P : Finset V) (d : V → ℝ)
    (sz : 200000 ≤ P.card) (nn : ∀ i ∈ P, 0 ≤ d i) (low : ∑ i ∈ P, d i < 1) :
    ∃ c T, Seed c P T d := by
  by_contra! no
  have step := fun c n b => @next_rank V P d sz nn no c n b
  have h0 : Spent P d 0 1 := ⟨∅,empty_subset _,rfl,by simpa using low⟩
  have h1 : Spent P d 2 0.9798604 := by
    have t := step table1 _ _ h0 (by decide) (by change 1 ≤ (1 : ℝ);exact le_rfl)
    change Spent P d 2 (1 - (((1:ℕ):ℝ)+1-(0:ℕ))*0.0100698) at t
    norm_num at t ⊢
    exact t
  have h2 : Spent P d 7 0.9297874 := by
    have t := step table2 _ _ h1 (by decide) (by change 0.9798604 ≤ (0.9798604 : ℝ);exact le_rfl)
    change Spent P d 7 (0.9798604 - (((6:ℕ):ℝ)+1-(2:ℕ))*0.0100146) at t
    norm_num at t ⊢
    exact t
  have h3 : Spent P d 12 0.8785349 := by
    have t := step table3 _ _ h2 (by decide) (by change 0.9297874 ≤ (0.9297874 : ℝ);exact le_rfl)
    change Spent P d 12 (0.9297874 - (((11:ℕ):ℝ)+1-(7:ℕ))*0.0102505) at t
    norm_num at t ⊢
    exact t
  have h4 : Spent P d 17 0.8262509 := by
    have t := step table4 _ _ h3 (by decide) (by change 0.8785349 ≤ (0.8785349 : ℝ);exact le_rfl)
    change Spent P d 17 (0.8785349 - (((16:ℕ):ℝ)+1-(12:ℕ))*0.0104568) at t
    norm_num at t ⊢
    exact t
  have h5 : Spent P d 22 0.7727979 := by
    have t := step table5 _ _ h4 (by decide) (by change 0.8262509 ≤ (0.8262509 : ℝ);exact le_rfl)
    change Spent P d 22 (0.8262509 - (((21:ℕ):ℝ)+1-(17:ℕ))*0.0106906) at t
    norm_num at t ⊢
    exact t
  have h6 : Spent P d 27 0.7182159 := by
    have t := step table6 _ _ h5 (by decide) (by change 0.7727979 ≤ (0.7727979 : ℝ);exact le_rfl)
    change Spent P d 27 (0.7727979 - (((26:ℕ):ℝ)+1-(22:ℕ))*0.0109164) at t
    norm_num at t ⊢
    exact t
  have h7 : Spent P d 32 0.6625749 := by
    have t := step table7 _ _ h6 (by decide) (by change 0.7182159 ≤ (0.7182159 : ℝ);exact le_rfl)
    change Spent P d 32 (0.7182159 - (((31:ℕ):ℝ)+1-(27:ℕ))*0.0111282) at t
    norm_num at t ⊢
    exact t
  have h8 : Spent P d 37 0.6056829 := by
    have t := step table8 _ _ h7 (by decide) (by change 0.6625749 ≤ (0.6625749 : ℝ);exact le_rfl)
    change Spent P d 37 (0.6625749 - (((36:ℕ):ℝ)+1-(32:ℕ))*0.0113784) at t
    norm_num at t ⊢
    exact t
  have h9 : Spent P d 42 0.5475204 := by
    have t := step table9 _ _ h8 (by decide) (by change 0.6056829 ≤ (0.6056829 : ℝ);exact le_rfl)
    change Spent P d 42 (0.6056829 - (((41:ℕ):ℝ)+1-(37:ℕ))*0.0116325) at t
    norm_num at t ⊢
    exact t
  have h10 : Spent P d 47 0.4879504 := by
    have t := step table10 _ _ h9 (by decide) (by change 0.5475204 ≤ (0.5475204 : ℝ);exact le_rfl)
    change Spent P d 47 (0.5475204 - (((46:ℕ):ℝ)+1-(42:ℕ))*0.011914) at t
    norm_num at t ⊢
    exact t
  have h11 : Spent P d 52 0.4268174 := by
    have t := step table11 _ _ h10 (by decide) (by change 0.4879504 ≤ (0.4879504 : ℝ);exact le_rfl)
    change Spent P d 52 (0.4879504 - (((51:ℕ):ℝ)+1-(47:ℕ))*0.0122266) at t
    norm_num at t ⊢
    exact t
  have h12 : Spent P d 57 0.3642109 := by
    have t := step table12 _ _ h11 (by decide) (by change 0.4268174 ≤ (0.4268174 : ℝ);exact le_rfl)
    change Spent P d 57 (0.4268174 - (((56:ℕ):ℝ)+1-(52:ℕ))*0.0125213) at t
    norm_num at t ⊢
    exact t
  have h13 : Spent P d 62 0.3000464 := by
    have t := step table13 _ _ h12 (by decide) (by change 0.3642109 ≤ (0.3642109 : ℝ);exact le_rfl)
    change Spent P d 62 (0.3642109 - (((61:ℕ):ℝ)+1-(57:ℕ))*0.0128329) at t
    norm_num at t ⊢
    exact t
  have h14 : Spent P d 67 0.2339279 := by
    have t := step table14 _ _ h13 (by decide) (by change 0.3000464 ≤ (0.3000464 : ℝ);exact le_rfl)
    change Spent P d 67 (0.3000464 - (((66:ℕ):ℝ)+1-(62:ℕ))*0.0132237) at t
    norm_num at t ⊢
    exact t
  have h15 : Spent P d 72 0.1677364 := by
    have t := step table15 _ _ h14 (by decide) (by change 0.2339279 ≤ (0.2339279 : ℝ);exact le_rfl)
    change Spent P d 72 (0.2339279 - (((71:ℕ):ℝ)+1-(67:ℕ))*0.0132383) at t
    norm_num at t ⊢
    exact t
  have h16 : Spent P d 77 0.1045244 := by
    have t := step table16 _ _ h15 (by decide) (by change 0.1677364 ≤ (0.1677364 : ℝ);exact le_rfl)
    change Spent P d 77 (0.1677364 - (((76:ℕ):ℝ)+1-(72:ℕ))*0.0126424) at t
    norm_num at t ⊢
    exact t
  have h17 : Spent P d 82 0.0450409 := by
    have t := step table17 _ _ h16 (by decide) (by change 0.1045244 ≤ (0.1045244 : ℝ);exact le_rfl)
    change Spent P d 82 (0.1045244 - (((81:ℕ):ℝ)+1-(77:ℕ))*0.0118967) at t
    norm_num at t ⊢
    exact t
  have h18 : Spent P d 87 (-0.0080291) := by
    have t := step table18 _ _ h17 (by decide) (by change 0.0450409 ≤ (0.0450409 : ℝ);exact le_rfl)
    change Spent P d 87 (0.0450409 - (((86:ℕ):ℝ)+1-(82:ℕ))*0.010614) at t
    norm_num at t ⊢
    exact t
  obtain ⟨S,_,_,h⟩ := h18
  have q : 0 ≤ ∑ i ∈ P \ S, d i := sum_nonneg fun _ h => nn _ (mem_sdiff.mp h).1
  linarith only [h,q]
end CaseA
