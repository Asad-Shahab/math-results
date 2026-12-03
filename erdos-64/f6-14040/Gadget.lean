import Lean
namespace EG19980

abbrev Port := Nat
def ports : List Port := [14,7,0]
def H15 : List (List Nat) := [[5,6],[3,5,8],[4,6,14],[1,4,5],[3,2,6],[1,3,0],[2,0,4],
  [12,13],[10,12,1],[11,13,14],[8,11,12],[10,9,13],[8,10,7],[9,7,11],[2,9]]
def Hn (x : Nat) := H15[x]!
def ds (x : Nat) := if ports.contains x then 2 else 3

def degreeOK : Bool := (List.range 15).all (fun v =>
  decide ((Hn v).length = ds v) &&
    (Hn v).all (fun w => decide (w < 15 ∧ w ≠ v) && (Hn w).contains v))
theorem degrees : degreeOK = true := by decide_cbv

def checkCycles (r : Nat) : Nat → List Nat → Bool
  | 0, _ => true
  | _+1, [] => true
  | n+1, v::ps => (! (decide ((v::ps).length = 4 ∨ (v::ps).length = 8) && (Hn v).contains r)) &&
     (Hn v).all (fun w => if (v::ps).contains w then true else checkCycles r n (w::v::ps))
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 2000000 in
theorem noCyclesData : (List.range 15).all (fun r => checkCycles r 8 [r]) = true := by decide_cbv

def hDist : List (List Nat) :=
 [[3, 4, 1, 3, 2, 4, 2, 3, 4, 1, 3, 2, 4, 2, 0], [5, 3, 4, 4, 5, 4, 5, 0, 2, 2, 2, 2, 1, 1, 3], [0, 2, 2, 2, 2, 1, 1, 5, 3, 4, 4, 5, 4, 5, 3]]
def getD (i v : Nat) : Nat := (hDist[i]!)[v]!
def distOK : Bool :=
  (List.range 3).all (fun i => decide (getD i ports[i]! = 0) &&
    (List.range 15).all (fun v => (Hn v).all (fun w =>
      decide (getD i v ≤ getD i w + 1))))
theorem distData : distOK = true := by decide_cbv
theorem portData : (getD 0 7, getD 0 0, getD 1 0) = (3,3,5) := by decide_cbv

#print axioms degrees
#print axioms noCyclesData
#print axioms distData
end EG19980
