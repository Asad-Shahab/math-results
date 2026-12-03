import MixedAssemble
import MixedBaseCharge

namespace F614040.Mixed
open EG64

/-- A cubic simple graph on exactly 12,224 vertices has no cycle
of length 4, 8, 16, 32 or 64. -/
theorem exists_cubic_12224_noPowersThrough64 :
    ∃ r : Fin 12224 → Fin 12224 → Prop,
      (∀ a b, r a b → r b a) ∧ (∀ a, ¬ r a a) ∧ CubicOn r ∧ PowersThrough64 r :=
  exists_cubic_12224_of_cycleCharge (fun {_} => mixedBaseCharge)

#print axioms exists_cubic_12224_noPowersThrough64
end F614040.Mixed
