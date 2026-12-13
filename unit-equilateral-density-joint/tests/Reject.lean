module

import JointNative

open C100a
open C100a.Joint

-- The disagreement score T*(x+y-2*x*y) attains T.
private def xorScore : Poly :=
  ((Poly.mono unitCost [0]).plus (.mono unitCost [1])).plus (.mono (-2*unitCost) [0,1])

private def penalty : Gate := .ask 0 (.endp 0) (.ask 1 (.endp 0) (.endp 2))

private def exactGoal : Goal := ⟨unitCost,2,[penalty]⟩

example : exactGoal.check 0 1 xorScore = true := by decide +kernel
example : {exactGoal with cap := unitCost - 1}.check 0 1 xorScore = false := by decide +kernel
example : {exactGoal with fees := []}.check 0 1 xorScore = false := by decide +kernel
example : {exactGoal with width := 3}.check 0 1 xorScore = false := by decide +kernel
example : {exactGoal with fees := [.ask 2 (.endp 0) penalty]}.check 0 1 xorScore = false := by
  decide +kernel

-- A transfer from a length-one to a length-two segment is not an isometry.
private def sample : Probe := {
  sx := 1, sy := 1, depth := 3, bound := 100,
  pts := #[⟨0,0,0,0⟩, ⟨1,0,0,0⟩, ⟨2,0,0,0⟩],
  rows := [.move 2 [0,1] [0,2]] }
example : geometry sample 1 = false := by decide +kernel
example : geometry {sample with rows := [.move 2 [0,1] [1,2]]} 1 = true := by decide +kernel
example : geometry {sample with rows := [.tri (-1) 0 1 2]} 1 = false := by decide +kernel

#eval "All eight finite checker examples passed."
