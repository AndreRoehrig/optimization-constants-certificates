import C89dDirect

namespace C89d.Parallel

/-- Split the finite calculation on this computer. These constants cover
the 12346 representatives with eight nonoverlapping consecutive ranges. -/
def workers := 8
def width := 1544

def one (kind : Hosts.Kind) (d : Direct.Data) (moves : List Nat) (hosts : Array Nat) (i : Nat) : Bool :=
  decide (0 ≤ Direct.sweep (Direct.ordered kind d) moves (BitVec.ofNat 28 hosts[i]!))

def chunk (kind : Hosts.Kind) (d : Direct.Data) (moves : List Nat) (hosts : Array Nat)
    (index : Nat) : Bool :=
  (List.range width).all fun j =>
    let i := index*width+j
    if i < 12346 then one kind d moves hosts i else true

def check (kind : Hosts.Kind) (d : Direct.Data) (moves : List Nat) (hosts : Array Nat) : Bool :=
  let jobs := (List.range workers).map fun i =>
    Task.spawn fun _ => chunk kind d moves hosts i
  jobs.all fun job => job.get

end C89d.Parallel
