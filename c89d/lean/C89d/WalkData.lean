import C89dDirect

namespace C89d.Walk

def text := include_str "../generated/walk.txt"
def lines := (text.splitOn "\n").toArray
def codes := (Hosts.naturals lines[0]!).getD #[]
def moves := ((Hosts.naturals lines[1]!).getD #[]).toList
def labels (i : Nat) (j : Fin 8) : Fin 8 := Fin.ofNat 8 ((codes[i]! >>> (3*j.val)) &&& 7)
def tables (text : String) : Direct.Data := ((Hosts.parse text).bind fun p => Direct.prepare p.1).getD #[]

end C89d.Walk
