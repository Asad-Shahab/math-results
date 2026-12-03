import MixedGraph
import EnumeratedTransport

namespace F614040.Mixed
open EG64

def decodeHost (i : Fin 14040) : F614040.A :=
  (⟨i.val / 15, by have := i.isLt; omega⟩, ⟨i.val % 15, Nat.mod_lt _ (by decide)⟩)

def encodeHost (a : F614040.A) : Fin 14040 :=
  ⟨15*a.1.val+a.2.val, by have := a.1.isLt; have := a.2.isLt; omega⟩

theorem encode_decodeHost (i : Fin 14040) : encodeHost (decodeHost i) = i := by
  apply Fin.eq_of_val_eq
  change 15*(i.val / 15) + i.val % 15 = i.val
  exact (Nat.add_comm _ _).trans (Nat.mod_add_div _ _)

theorem decode_encodeHost (a : F614040.A) : decodeHost (encodeHost a) = a := by
  have h := a.2.isLt
  apply Prod.ext <;> apply Fin.eq_of_val_eq
  · change (15*a.1.val+a.2.val)/15 = a.1.val
    omega
  · change (15*a.1.val+a.2.val)%15 = a.2.val
    omega

def isAllowed14040 (i : Fin 14040) : Bool :=
  permitted (short (i.val / 15)) (i.val % 15)

def allowed14040 : List (Fin 14040) := (List.finRange 14040).filter isAllowed14040

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allowedCount : allowed14040.length = 12224 := by decide +kernel

theorem validDecoded (i : {i // i ∈ allowed14040}) :
    permitted (short (decodeHost i.val).1.val) (decodeHost i.val).2.val = true :=
  (List.mem_filter.mp i.property).2

def decodeAllowed (i : {i // i ∈ allowed14040}) : A :=
  ⟨decodeHost i.val, validDecoded i⟩

def allVertices : List A := allowed14040.attach.map decodeAllowed

theorem allVerticesCount : allVertices.length = 12224 := by
  rw [allVertices, List.length_map, List.length_attach, allowedCount]

theorem allVerticesNodup : allVertices.Nodup := by
  unfold allVertices
  rw [List.Nodup, List.pairwise_map, List.pairwise_iff_getElem]
  intro i j hi hj hij he
  have eq := congrArg (fun a : A => encodeHost a.val) he
  simp only [List.getElem_attach, decodeAllowed, encode_decodeHost] at eq
  have hnd := (List.nodup_finRange 14040).filter isAllowed14040
  have := (List.Nodup.getElem_inj hnd).mp eq
  omega

theorem allVerticesExhaustive (a : A) : a ∈ allVertices := by
  let i := encodeHost a.val
  have hi : i ∈ allowed14040 := List.mem_filter.mpr ⟨List.mem_finRange i, by
    change permitted (short (decodeHost i).1.val) (decodeHost i).2.val = true
    change permitted (short (decodeHost (encodeHost a.val)).1.val)
      (decodeHost (encodeHost a.val)).2.val = true
    rw [decode_encodeHost]
    exact a.property⟩
  apply List.mem_map.mpr
  refine ⟨⟨i,hi⟩, List.mem_attach _ _, Subtype.ext ?_⟩
  exact decode_encodeHost a.val

noncomputable def transport12224 : FinTransport A 12224 :=
  FinTransport.ofList allVertices allVerticesCount allVerticesNodup allVerticesExhaustive

#print axioms transport12224
end F614040.Mixed
