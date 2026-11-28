module
public import Green17.PhysicalPrefixWeakLimit

public section
open MeasureTheory Filter
open scoped Topology BigOperators BoundedContinuousFunction
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

@[expose] def physicalPrefixCoeffIndex {m : ℕ} (r : ℕ) (h : Fin m → Fin 3) : ℕ :=
  Nat.pair r (Encodable.encode h)

@[expose] def physicalPrefixCoeffHead (m r : ℕ) : Fin m → Fin 3 :=
  (Encodable.decode (α := Fin m → Fin 3) (Nat.unpair r).2).getD (fun _ => 0)

theorem physicalPrefixCoeffIndex_base {m : ℕ} (r : ℕ) (h : Fin m → Fin 3) :
    (Nat.unpair (physicalPrefixCoeffIndex r h)).1 = r := by
  rw [physicalPrefixCoeffIndex,Nat.unpair_pair]

theorem physicalPrefixCoeffIndex_head {m : ℕ} (r : ℕ) (h : Fin m → Fin 3) :
    physicalPrefixCoeffHead m (physicalPrefixCoeffIndex r h) = h := by
  rw [physicalPrefixCoeffHead,physicalPrefixCoeffIndex,Nat.unpair_pair,Encodable.encodek]
  rfl

@[expose] def physicalPrefixPhaseIndex (v : ℕ) : ℕ × ℕ × Fin 3 :=
  (Encodable.decode (α := ℕ × ℕ × Fin 3) v).getD (0,0,0)

@[expose] def physicalPrefixSelect {J : Type*} {m : ℕ} (g : J ↪ ℕ × Fin 3) :
    (J × (Fin m → Fin 3)) ↪ ℕ where
  toFun a := Encodable.encode (m,physicalPrefixCoeffIndex (g a.1).1 a.2,(g a.1).2)
  inj' := by
    rintro ⟨a,h⟩ ⟨b,t⟩ he
    have H := Encodable.encode_injective he
    have hr := congrArg (fun v : ℕ × ℕ × Fin 3 => v.2.1) H
    have hj : g a = g b := Prod.ext
      (by simpa only [physicalPrefixCoeffIndex_base] using congrArg (fun x => (Nat.unpair x).1) hr)
      (congrArg (fun v : ℕ × ℕ × Fin 3 => v.2.2) H)
    have ht : h = t := by
      simpa only [physicalPrefixCoeffIndex_head] using congrArg (physicalPrefixCoeffHead m) hr
    exact Prod.ext (g.injective hj) ht

theorem physicalPrefixSelect_decode {J : Type*} {m : ℕ} (g : J ↪ ℕ × Fin 3)
    (j : J) (h : Fin m → Fin 3) :
    physicalPrefixPhaseIndex (physicalPrefixSelect g (j,h)) =
      (m,physicalPrefixCoeffIndex (g j).1 h,(g j).2) := by
  unfold physicalPrefixPhaseIndex physicalPrefixSelect
  change (Encodable.decode (Encodable.encode (m,physicalPrefixCoeffIndex (g j).1 h,(g j).2))).getD _ = _
  rw [Encodable.encodek]
  rfl

#print axioms physicalPrefixSelect_decode
end Green17.PhaseHaar
