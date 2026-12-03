import BaseGirth
import Bipartite
import MinCycleChecks
import HalfRows
namespace F614040

theorem mixedBaseCharge {n : Nat} (c : EG64.ClosedSeq V B n) :
    65 ≤ EG64.cycleCharge chargeMix c :=
  mixedConditional c (baseGirth c) (baseEven c) allHalf

#print axioms mixedBaseCharge
end F614040
