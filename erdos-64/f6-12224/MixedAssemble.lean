import MixedDegree
import MixedCardinality

namespace F614040.Mixed
open EG64

def weightedMixed : WeightedLift A V R B where
  fiber := f
  dist := D
  charge := chargeMix
  degree := atMostThree
  symm := fun {_ _} => bSym
  irr := bIrrefl
  base := fun {_ _} h ne => (outsideEdge h ne).1
  unique := fun {_ _ _ _} => uniqueOutside
  zeroDist := gadgetZero
  stepDist := fun {_ _ _} => gadgetStep
  ports := fun {_ _ _ _} => gadgetPorts

theorem mixed_gadget_excludes_Powers {k : Nat} (lo : 2 ≤ k) (hi : k ≤ 6)
    (c : ClosedSeq A R (2^k))
    (h : ∀ i, i < 2^k → f (c.x i) = f (c.x (i+1))) : False := by
  apply contained_noBadLength c ?_ h
  have hs : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> unfold BadLength <;> decide

theorem exists_cubic_12224_of_cycleCharge
    (hweight : ∀ {m} (b : ClosedSeq V B m), 65 ≤ cycleCharge chargeMix b) :
    ∃ r : Fin 12224 → Fin 12224 → Prop,
      (∀ a b, r a b → r b a) ∧ (∀ a, ¬ r a a) ∧ CubicOn r ∧ PowersThrough64 r :=
  weightedMixed.finWitness (fun {_} => hweight)
    (fun _ => mixed_gadget_excludes_Powers) (fun {_ _} => rSym) rIrrefl
    preciselyThree transport12224

#print axioms exists_cubic_12224_of_cycleCharge
end F614040.Mixed
