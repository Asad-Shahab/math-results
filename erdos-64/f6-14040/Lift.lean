import ShapeData
import Gadget
namespace F614040
abbrev LiftVertex := Nat × Nat
def PortNbr (u w : Nat) : Nat :=
  if w = 14 then chosen u else
    let others := (nbr u).filter (fun v => v ≠ chosen u)
    if w = 7 then others[0]! else others[1]!
def portAt (u v : Nat) : Nat :=
  if v = chosen u then 14 else if v = PortNbr u 7 then 7 else 0

def liftNbr (x : LiftVertex) : List LiftVertex :=
  let u := x.1
  let w := x.2
  let inside := (EG19980.Hn w).map (fun z => (u,z))
  if EG19980.ports.contains w then
    let v := PortNbr u w
    (v,portAt v u)::inside
  else inside

def portGood (u : Nat) : Bool :=
  EG19980.ports.all (fun w =>
    let v := PortNbr u w
    (nbr u).contains v && (portAt u v == w)) &&
  (nbr u).all (fun v => (EG19980.ports.contains (portAt u v)) &&
                       (PortNbr u (portAt u v) == v))

theorem hGadget (w : Nat) (hw : w < 15) :
    (EG19980.Hn w).length = EG19980.ds w ∧
      (∀ z, z ∈ EG19980.Hn w → z < 15 ∧ z ≠ w ∧ w ∈ EG19980.Hn z) := by
  have h := (List.all_eq_true.mp EG19980.degrees) w (List.mem_range.mpr hw)
  have q := Bool.and_eq_true_iff.mp h
  constructor
  · exact of_decide_eq_true q.1
  · intro z hz
    have a := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp q.2) z hz)
    have b : z < 15 ∧ z ≠ w := of_decide_eq_true a.1
    exact ⟨b.1,b.2,(List.contains_iff_mem.mp a.2)⟩
end F614040
