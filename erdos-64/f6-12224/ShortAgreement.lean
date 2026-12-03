import MixedCharge
namespace F614040
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem shortBitAgreement (u : Nat) (h : u < 936) : short u = shortLabels.contains u := by
  have ok : (List.range 936).all (fun v => short v == shortLabels.contains v) = true := by
    decide +kernel
  exact beq_iff_eq.mp ((List.all_eq_true.mp ok) u (List.mem_range.mpr h))
end F614040
