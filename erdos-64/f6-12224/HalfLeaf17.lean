import HalfRun
namespace F614040
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem halfPart17 : (List.range 12).all (fun j => fullHalf (j+204)) = true := by decide +kernel
end F614040
