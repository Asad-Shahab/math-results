import HalfRun
namespace F614040
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem halfPart18 : (List.range 12).all (fun j => fullHalf (j+216)) = true := by decide +kernel
theorem halfPart19 : (List.range 12).all (fun j => fullHalf (j+228)) = true := by decide +kernel
theorem halfPart20 : (List.range 12).all (fun j => fullHalf (j+240)) = true := by decide +kernel
theorem halfPart21 : (List.range 12).all (fun j => fullHalf (j+252)) = true := by decide +kernel
theorem halfPart22 : (List.range 12).all (fun j => fullHalf (j+264)) = true := by decide +kernel
theorem halfPart23 : (List.range 12).all (fun j => fullHalf (j+276)) = true := by decide +kernel
end F614040
