import HalfRun
namespace F614040
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem halfPart48 : (List.range 12).all (fun j => fullHalf (j+576)) = true := by decide +kernel
theorem halfPart49 : (List.range 12).all (fun j => fullHalf (j+588)) = true := by decide +kernel
theorem halfPart50 : (List.range 12).all (fun j => fullHalf (j+600)) = true := by decide +kernel
theorem halfPart51 : (List.range 12).all (fun j => fullHalf (j+612)) = true := by decide +kernel
theorem halfPart52 : (List.range 12).all (fun j => fullHalf (j+624)) = true := by decide +kernel
theorem halfPart53 : (List.range 12).all (fun j => fullHalf (j+636)) = true := by decide +kernel
end F614040
