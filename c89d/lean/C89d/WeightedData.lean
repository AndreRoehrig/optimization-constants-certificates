import C89dFinite

namespace C89d.Weighted

/-- Integer factors obtained from the PPSS flag data with the blue-seven-clique
penalty. The checker also processes the eight hosts containing a blue K7. -/
def data : String := include_str "../generated/ppss.txt"

set_option maxHeartbeats 0 in
theorem all_host_coefficients : Hosts.verify .weighted data = true := by native_decide

end C89d.Weighted
