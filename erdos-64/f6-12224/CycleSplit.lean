import CycleSum
import PortProof
namespace F614040
open EG64
def halfF (x : Nat→Nat) (d : Nat) : Half :=
  ⟨x (d+1),x 1,x d,tailCost x d⟩
def halfR (x : Nat→Nat) (m d : Nat) : Half :=
  halfF (fun j => x (m-j)) d
set_option maxHeartbeats 0
set_option maxRecDepth 5000
theorem splitCharge16 (c : ClosedSeq (Fin 936) B 16) :
    pairCharge (c.x 0).val (halfF (fun j => (c.x j).val) 7)
      (halfR (fun j => (c.x j).val) 16 7) = cycleCharge chargeMix c := by
  let x : Nat → Nat := fun j => (c.x j).val
  change (chargeRaw (x 0) (x 1) (x 2) + (chargeRaw (x 1) (x 2) (x 3) + (chargeRaw (x 2) (x 3) (x 4) + (chargeRaw (x 3) (x 4) (x 5) + (chargeRaw (x 4) (x 5) (x 6) + (chargeRaw (x 5) (x 6) (x 7) + (chargeRaw (x 6) (x 7) (x 8) + 0))))))) + (chargeRaw (x 16) (x 15) (x 14) + (chargeRaw (x 15) (x 14) (x 13) + (chargeRaw (x 14) (x 13) (x 12) + (chargeRaw (x 13) (x 12) (x 11) + (chargeRaw (x 12) (x 11) (x 10) + (chargeRaw (x 11) (x 10) (x 9) + (chargeRaw (x 10) (x 9) (x 8) + 0))))))) +
    chargeRaw (x 1) (x 0) (x 15) + chargeRaw (x 7) (x 8) (x 9) =
    (chargeRaw (x 15) (x 0) (x 1) + (chargeRaw (x 0) (x 1) (x 2) + (chargeRaw (x 1) (x 2) (x 3) + (chargeRaw (x 2) (x 3) (x 4) + (chargeRaw (x 3) (x 4) (x 5) + (chargeRaw (x 4) (x 5) (x 6) + (chargeRaw (x 5) (x 6) (x 7) + (chargeRaw (x 6) (x 7) (x 8) + (chargeRaw (x 7) (x 8) (x 9) + (chargeRaw (x 8) (x 9) (x 10) + (chargeRaw (x 9) (x 10) (x 11) + (chargeRaw (x 10) (x 11) (x 12) + (chargeRaw (x 11) (x 12) (x 13) + (chargeRaw (x 12) (x 13) (x 14) + (chargeRaw (x 13) (x 14) (x 15) + (chargeRaw (x 14) (x 15) (x 0) + 0))))))))))))))))
  have close : x 16 = x 0 := congrArg Fin.val c.close
  rw [close]
  rw [chargeSymm (x 0) (x 15) (x 14)]
  rw [chargeSymm (x 15) (x 14) (x 13)]
  rw [chargeSymm (x 14) (x 13) (x 12)]
  rw [chargeSymm (x 13) (x 12) (x 11)]
  rw [chargeSymm (x 12) (x 11) (x 10)]
  rw [chargeSymm (x 11) (x 10) (x 9)]
  rw [chargeSymm (x 10) (x 9) (x 8)]
  rw [chargeSymm (x 1) (x 0) (x 15)]
  omega
theorem splitCharge18 (c : ClosedSeq (Fin 936) B 18) :
    pairCharge (c.x 0).val (halfF (fun j => (c.x j).val) 8)
      (halfR (fun j => (c.x j).val) 18 8) = cycleCharge chargeMix c := by
  let x : Nat → Nat := fun j => (c.x j).val
  change (chargeRaw (x 0) (x 1) (x 2) + (chargeRaw (x 1) (x 2) (x 3) + (chargeRaw (x 2) (x 3) (x 4) + (chargeRaw (x 3) (x 4) (x 5) + (chargeRaw (x 4) (x 5) (x 6) + (chargeRaw (x 5) (x 6) (x 7) + (chargeRaw (x 6) (x 7) (x 8) + (chargeRaw (x 7) (x 8) (x 9) + 0)))))))) + (chargeRaw (x 18) (x 17) (x 16) + (chargeRaw (x 17) (x 16) (x 15) + (chargeRaw (x 16) (x 15) (x 14) + (chargeRaw (x 15) (x 14) (x 13) + (chargeRaw (x 14) (x 13) (x 12) + (chargeRaw (x 13) (x 12) (x 11) + (chargeRaw (x 12) (x 11) (x 10) + (chargeRaw (x 11) (x 10) (x 9) + 0)))))))) +
    chargeRaw (x 1) (x 0) (x 17) + chargeRaw (x 8) (x 9) (x 10) =
    (chargeRaw (x 17) (x 0) (x 1) + (chargeRaw (x 0) (x 1) (x 2) + (chargeRaw (x 1) (x 2) (x 3) + (chargeRaw (x 2) (x 3) (x 4) + (chargeRaw (x 3) (x 4) (x 5) + (chargeRaw (x 4) (x 5) (x 6) + (chargeRaw (x 5) (x 6) (x 7) + (chargeRaw (x 6) (x 7) (x 8) + (chargeRaw (x 7) (x 8) (x 9) + (chargeRaw (x 8) (x 9) (x 10) + (chargeRaw (x 9) (x 10) (x 11) + (chargeRaw (x 10) (x 11) (x 12) + (chargeRaw (x 11) (x 12) (x 13) + (chargeRaw (x 12) (x 13) (x 14) + (chargeRaw (x 13) (x 14) (x 15) + (chargeRaw (x 14) (x 15) (x 16) + (chargeRaw (x 15) (x 16) (x 17) + (chargeRaw (x 16) (x 17) (x 0) + 0))))))))))))))))))
  have close : x 18 = x 0 := congrArg Fin.val c.close
  rw [close]
  rw [chargeSymm (x 0) (x 17) (x 16)]
  rw [chargeSymm (x 17) (x 16) (x 15)]
  rw [chargeSymm (x 16) (x 15) (x 14)]
  rw [chargeSymm (x 15) (x 14) (x 13)]
  rw [chargeSymm (x 14) (x 13) (x 12)]
  rw [chargeSymm (x 13) (x 12) (x 11)]
  rw [chargeSymm (x 12) (x 11) (x 10)]
  rw [chargeSymm (x 11) (x 10) (x 9)]
  rw [chargeSymm (x 1) (x 0) (x 17)]
  omega
theorem splitCharge20 (c : ClosedSeq (Fin 936) B 20) :
    pairCharge (c.x 0).val (halfF (fun j => (c.x j).val) 9)
      (halfR (fun j => (c.x j).val) 20 9) = cycleCharge chargeMix c := by
  let x : Nat → Nat := fun j => (c.x j).val
  change (chargeRaw (x 0) (x 1) (x 2) + (chargeRaw (x 1) (x 2) (x 3) + (chargeRaw (x 2) (x 3) (x 4) + (chargeRaw (x 3) (x 4) (x 5) + (chargeRaw (x 4) (x 5) (x 6) + (chargeRaw (x 5) (x 6) (x 7) + (chargeRaw (x 6) (x 7) (x 8) + (chargeRaw (x 7) (x 8) (x 9) + (chargeRaw (x 8) (x 9) (x 10) + 0))))))))) + (chargeRaw (x 20) (x 19) (x 18) + (chargeRaw (x 19) (x 18) (x 17) + (chargeRaw (x 18) (x 17) (x 16) + (chargeRaw (x 17) (x 16) (x 15) + (chargeRaw (x 16) (x 15) (x 14) + (chargeRaw (x 15) (x 14) (x 13) + (chargeRaw (x 14) (x 13) (x 12) + (chargeRaw (x 13) (x 12) (x 11) + (chargeRaw (x 12) (x 11) (x 10) + 0))))))))) +
    chargeRaw (x 1) (x 0) (x 19) + chargeRaw (x 9) (x 10) (x 11) =
    (chargeRaw (x 19) (x 0) (x 1) + (chargeRaw (x 0) (x 1) (x 2) + (chargeRaw (x 1) (x 2) (x 3) + (chargeRaw (x 2) (x 3) (x 4) + (chargeRaw (x 3) (x 4) (x 5) + (chargeRaw (x 4) (x 5) (x 6) + (chargeRaw (x 5) (x 6) (x 7) + (chargeRaw (x 6) (x 7) (x 8) + (chargeRaw (x 7) (x 8) (x 9) + (chargeRaw (x 8) (x 9) (x 10) + (chargeRaw (x 9) (x 10) (x 11) + (chargeRaw (x 10) (x 11) (x 12) + (chargeRaw (x 11) (x 12) (x 13) + (chargeRaw (x 12) (x 13) (x 14) + (chargeRaw (x 13) (x 14) (x 15) + (chargeRaw (x 14) (x 15) (x 16) + (chargeRaw (x 15) (x 16) (x 17) + (chargeRaw (x 16) (x 17) (x 18) + (chargeRaw (x 17) (x 18) (x 19) + (chargeRaw (x 18) (x 19) (x 0) + 0))))))))))))))))))))
  have close : x 20 = x 0 := congrArg Fin.val c.close
  rw [close]
  rw [chargeSymm (x 0) (x 19) (x 18)]
  rw [chargeSymm (x 19) (x 18) (x 17)]
  rw [chargeSymm (x 18) (x 17) (x 16)]
  rw [chargeSymm (x 17) (x 16) (x 15)]
  rw [chargeSymm (x 16) (x 15) (x 14)]
  rw [chargeSymm (x 15) (x 14) (x 13)]
  rw [chargeSymm (x 14) (x 13) (x 12)]
  rw [chargeSymm (x 13) (x 12) (x 11)]
  rw [chargeSymm (x 12) (x 11) (x 10)]
  rw [chargeSymm (x 1) (x 0) (x 19)]
  omega
end F614040
