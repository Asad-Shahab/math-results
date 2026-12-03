import HalfRun
namespace F614040
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem halfPart24 : (List.range 12).all (fun j => fullHalf (j+288)) = true := by decide +kernel
theorem halfPart25 : (List.range 12).all (fun j => fullHalf (j+300)) = true := by decide +kernel
theorem halfPart26 : (List.range 12).all (fun j => fullHalf (j+312)) = true := by decide +kernel
theorem halfPart27 : (List.range 12).all (fun j => fullHalf (j+324)) = true := by decide +kernel
theorem halfPart28 : (List.range 12).all (fun j => fullHalf (j+336)) = true := by decide +kernel
theorem halfPart29 : (List.range 12).all (fun j => fullHalf (j+348)) = true := by decide +kernel
end F614040
