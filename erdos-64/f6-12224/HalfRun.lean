import HalfCertificate
namespace F614040
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def fullHalf (u : Nat) : Bool := checkHalves u 7 && checkHalves u 8 && checkHalves u 9
end F614040
