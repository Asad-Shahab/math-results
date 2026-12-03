import HalfRun
namespace F614040
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem halfPart72 : (List.range 12).all (fun j => fullHalf (j+864)) = true := by decide +kernel
theorem halfPart73 : (List.range 12).all (fun j => fullHalf (j+876)) = true := by decide +kernel
theorem halfPart74 : (List.range 12).all (fun j => fullHalf (j+888)) = true := by decide +kernel
theorem halfPart75 : (List.range 12).all (fun j => fullHalf (j+900)) = true := by decide +kernel
theorem halfPart76 : (List.range 12).all (fun j => fullHalf (j+912)) = true := by decide +kernel
theorem halfPart77 : (List.range 12).all (fun j => fullHalf (j+924)) = true := by decide +kernel
end F614040
