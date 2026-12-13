module

public import C100aNative.Radial
public meta import C100aNative.Radial
public meta import C100aNative.Check

@[expose] public section

namespace C100a

def radialData : Cert := (Parse.decode (include_str "weights.txt")).getD default

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checkedAxis : Radial.verify radialData = true := by native_decide

#print axioms checkedAxis

end C100a
