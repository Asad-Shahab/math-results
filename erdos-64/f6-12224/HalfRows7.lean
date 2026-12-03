import HalfRun
namespace F614040
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem halfPart42 : (List.range 12).all (fun j => fullHalf (j+504)) = true := by decide +kernel
theorem halfPart43 : (List.range 12).all (fun j => fullHalf (j+516)) = true := by decide +kernel
theorem halfPart44 : (List.range 12).all (fun j => fullHalf (j+528)) = true := by decide +kernel
theorem halfPart45 : (List.range 12).all (fun j => fullHalf (j+540)) = true := by decide +kernel
theorem halfPart46 : (List.range 12).all (fun j => fullHalf (j+552)) = true := by decide +kernel
theorem halfPart47 : (List.range 12).all (fun j => fullHalf (j+564)) = true := by decide +kernel
end F614040
