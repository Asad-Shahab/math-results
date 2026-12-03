import HalfRun
namespace F614040
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem halfPart36 : (List.range 12).all (fun j => fullHalf (j+432)) = true := by decide +kernel
theorem halfPart37 : (List.range 12).all (fun j => fullHalf (j+444)) = true := by decide +kernel
theorem halfPart38 : (List.range 12).all (fun j => fullHalf (j+456)) = true := by decide +kernel
theorem halfPart39 : (List.range 12).all (fun j => fullHalf (j+468)) = true := by decide +kernel
theorem halfPart40 : (List.range 12).all (fun j => fullHalf (j+480)) = true := by decide +kernel
theorem halfPart41 : (List.range 12).all (fun j => fullHalf (j+492)) = true := by decide +kernel
end F614040
