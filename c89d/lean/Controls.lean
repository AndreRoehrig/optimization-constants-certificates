import C89d

namespace C89d.Controls

/-- A list of the correct length made entirely of duplicate graphs fails coverage. -/
example : Hosts.cover (Array.replicate 12346 0) = false := by native_decide

/-- This is graph 905 in Pinho's graph6 input. Its exact ordered slack agrees
with the predecessor checker after removing that checker's extra denominator. -/
theorem worst_six_host : Direct.sweep (Direct.ordered .six Pinho.checkedFactors) Walk.moves
    (BitVec.ofNat 28 66059264) = 80652135479055120 := by native_decide

/-- Increasing the proposed six-clique lower bound by 10⁻¹¹ removes 10¹³
from each ordered score at this scale. The same graph disproves that certificate. -/
theorem raised_six_fails : Direct.sweep
    (fun w => Direct.ordered .six Pinho.checkedFactors w - 10^13) Walk.moves
    (BitVec.ofNat 28 66059264) < 0 := by native_decide

#check worst_six_host
#check raised_six_fails

end C89d.Controls
