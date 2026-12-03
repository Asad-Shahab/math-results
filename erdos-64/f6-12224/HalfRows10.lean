import HalfRun
namespace F614040
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem halfPart60 : (List.range 12).all (fun j => fullHalf (j+720)) = true := by decide +kernel
theorem halfPart61 : (List.range 12).all (fun j => fullHalf (j+732)) = true := by decide +kernel
theorem halfPart62 : (List.range 12).all (fun j => fullHalf (j+744)) = true := by decide +kernel
theorem halfPart63 : (List.range 12).all (fun j => fullHalf (j+756)) = true := by decide +kernel
theorem halfPart64 : (List.range 12).all (fun j => fullHalf (j+768)) = true := by decide +kernel
theorem halfPart65 : (List.range 12).all (fun j => fullHalf (j+780)) = true := by decide +kernel
end F614040
