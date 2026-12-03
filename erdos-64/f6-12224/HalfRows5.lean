import HalfRun
namespace F614040
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem halfPart30 : (List.range 12).all (fun j => fullHalf (j+360)) = true := by decide +kernel
theorem halfPart31 : (List.range 12).all (fun j => fullHalf (j+372)) = true := by decide +kernel
theorem halfPart32 : (List.range 12).all (fun j => fullHalf (j+384)) = true := by decide +kernel
theorem halfPart33 : (List.range 12).all (fun j => fullHalf (j+396)) = true := by decide +kernel
theorem halfPart34 : (List.range 12).all (fun j => fullHalf (j+408)) = true := by decide +kernel
theorem halfPart35 : (List.range 12).all (fun j => fullHalf (j+420)) = true := by decide +kernel
end F614040
