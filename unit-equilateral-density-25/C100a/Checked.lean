module

public import C100aNative.Check
public meta import C100aNative.Check

@[expose] public section

namespace C100a

def certificate : Cert := (Parse.decode (include_str "certificate.txt")).getD default

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked : certificate.ok = true := by native_decide

#print axioms checked

end C100a
