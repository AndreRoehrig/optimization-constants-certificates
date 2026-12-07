import C89dFinite

namespace C89d.Pinho

/-- Pinho's frozen integer square factors, followed by the order-eight
representatives. The input preparation checks the published SHA-256. -/
def data : String := include_str "../generated/pinho.txt"

set_option maxHeartbeats 0 in
theorem all_host_coefficients : Hosts.verify .six data = true := by native_decide

end C89d.Pinho
