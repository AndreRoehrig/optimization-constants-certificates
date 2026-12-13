module

public import JointNative
public import C100a.CheckedAxis
public meta import JointNative
public meta import C100a.CheckedAxis

@[expose] public section

namespace C100a

def certificate : Cert :=
  {radialData with blocks := (Joint.Load.blocks
    (include_str "base.txt") (include_str "moves.txt")).getD []}

def witness : Joint.Pair :=
  (Joint.Load.pair (include_str "left.txt") (include_str "right.txt")).getD default

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checked : Joint.check witness certificate = true := by native_decide

theorem checkedRadial : Radial.verify certificate = true := by
  have eq (c : Cert) (ps : List Probe) : Radial.verify {c with blocks := ps} = Radial.verify c := by rfl
  unfold certificate
  rw [eq]
  exact checkedAxis

#print axioms checked

end C100a
