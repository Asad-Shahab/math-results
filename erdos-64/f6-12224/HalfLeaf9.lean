import HalfRun
namespace F614040
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem halfPart9 : (List.range 12).all (fun j => fullHalf (j+108)) = true := by decide +kernel
end F614040
