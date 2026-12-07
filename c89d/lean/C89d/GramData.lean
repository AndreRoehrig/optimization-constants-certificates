import C89d.Gram
import C89d.PinhoData
import C89d.WeightedData

set_option maxHeartbeats 0 in
theorem C89d.Pinho.valid_factors : C89d.Direct.ValidData (C89d.Walk.tables C89d.Pinho.data) := by
  native_decide

set_option maxHeartbeats 0 in
theorem C89d.Weighted.valid_factors : C89d.Direct.ValidData (C89d.Walk.tables C89d.Weighted.data) := by
  native_decide
