import Base
import PortProof
namespace F614040
theorem baseGirth {n : Nat} (c : EG64.ClosedSeq V B n) : 16 ≤ n := by
  by_cases hl : 16 ≤ n
  · exact hl
  · exfalso
    exact noShortCycle (nbr:=nbr) n (by omega) c.lengthAtLeastThree
      (fun j => (c.x j).val) (fun i hi => bSym (c.adjacent i hi)) c.adjacent
      (fun i j hi hj h => c.injective i j hi hj (Fin.ext h))
      (congrArg Fin.val c.close)
      (opposite (c.x 0).isLt (c.adjacent 0 (by have := c.lengthAtLeastThree; omega)))
end F614040
