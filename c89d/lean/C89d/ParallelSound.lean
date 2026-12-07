import C89dParallel
import Mathlib.Tactic

namespace C89d.Parallel

theorem sound {kind : Hosts.Kind} {d : Direct.Data} {moves : List Nat} {hosts : Array Nat}
    (proved : check kind d moves hosts = true) (i : Fin 12346) :
    0 ≤ Direct.sweep (Direct.ordered kind d) moves (BitVec.ofNat 28 hosts[i.val]!) := by
  have jobs : ∀ k ∈ List.range workers, chunk kind d moves hosts k = true := by
    intro k hk
    let f (j : Nat) := Task.spawn fun _ => chunk kind d moves hosts j
    have mem : f k ∈ (List.range workers).map f := List.mem_map_of_mem hk
    have all : ((List.range workers).map f).all (fun task => task.get) = true := proved
    have got : (f k).get = true := List.all_eq_true.mp all (f k) mem
    have getSpawn (g : Unit → Bool) : (Task.spawn g).get = g () := rfl
    simpa only [f,getSpawn] using got
  have hi := i.isLt
  have hb : i.val / width ∈ List.range workers := by simp [width,workers]; omega
  have hj : i.val % width ∈ List.range width := by simp [width]; omega
  have h := jobs _ hb
  simp only [chunk,List.all_eq_true] at h
  have out := h _ hj
  have eq : i.val / width * width + i.val % width = i.val := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  simpa [eq,hi,one] using out

end C89d.Parallel
