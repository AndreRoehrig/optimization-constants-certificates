module

public import C100a.Checked
public import C100aNative.Radial
public meta import C100aNative.Radial
public meta import C100a.Checked

@[expose] public section

namespace C100a

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checkedAxis : Radial.verify certificate = true := by native_decide

#print axioms checkedAxis

end C100a
