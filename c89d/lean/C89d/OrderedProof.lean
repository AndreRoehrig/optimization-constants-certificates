import C89d.ParallelSound
import C89d.WalkData
import C89d.PinhoData
import C89d.WeightedData
import C89d.Cover

namespace C89d
namespace Pinho

def checkedFactors := Walk.tables data

set_option maxHeartbeats 0 in
theorem ordered_slacks : ∀ i : Fin 12346, 0 ≤ Direct.sweep (Direct.ordered .six checkedFactors)
    Walk.moves (BitVec.ofNat 28 (Cover.representatives 8)[i.val]!) :=
  Parallel.sound (by native_decide)

end Pinho
namespace Weighted

def checkedFactors := Walk.tables data

set_option maxHeartbeats 0 in
theorem ordered_slacks : ∀ i : Fin 12346, 0 ≤ Direct.sweep (Direct.ordered .weighted checkedFactors)
    Walk.moves (BitVec.ofNat 28 (Cover.representatives 8)[i.val]!) :=
  Parallel.sound (by native_decide)

end Weighted
end C89d
