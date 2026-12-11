module
public import Green17.WickMonomialExpansion

public section
namespace Green17.SymmetricChaos

variable {J : Type*}

@[expose] def wkErasePosition (L : List J) (j : Fin L.length)
    (k : Fin (L.eraseIdx j.val).length) : {i : Fin L.length // i ≠ j} :=
  let n := if k.val < j.val then k.val else k.val + 1
  have hlen : (L.eraseIdx j.val).length = L.length-1 := by
    rw [List.length_eraseIdx, ite_eq_left j.isLt]
  ⟨⟨n, by dsimp [n]; split <;> omega⟩, by
    intro h
    have he := congrArg Fin.val h
    dsimp [n] at he
    split at he <;> omega⟩

@[expose] noncomputable def wkErasePositionEquiv (L : List J) (j : Fin L.length) :
    Fin (L.eraseIdx j.val).length ≃ {i : Fin L.length // i ≠ j} :=
  Equiv.ofBijective (wkErasePosition L j) ⟨by
    intro k l h
    have he : (if k.val < j.val then k.val else k.val+1) =
        (if l.val < j.val then l.val else l.val+1) :=
      congrArg (fun x : {i : Fin L.length // i ≠ j} => x.val.val) h
    apply Fin.ext
    split at he <;> split at he <;> omega, by
    intro i
    have hneq : i.val.val ≠ j.val := fun h => i.property (Fin.ext h)
    have hlen : (L.eraseIdx j.val).length = L.length - 1 := by
      rw [List.length_eraseIdx, ite_eq_left j.isLt]
    let k := if i.val.val < j.val then i.val.val else i.val.val-1
    have hk : k < (L.eraseIdx j.val).length := by
      rw [hlen]
      dsimp [k]
      have h := i.val.isLt
      split <;> omega
    refine ⟨⟨k,hk⟩, Subtype.ext (Fin.ext ?_)⟩
    change (if k < j.val then k else k+1) = i.val.val
    by_cases h : i.val.val < j.val
    · simp only [k, if_pos h]
    · have h' : ¬ i.val.val-1 < j.val := by omega
      simp only [k, if_neg h, if_neg h']
      omega⟩

theorem wkErasePosition_get (L : List J) (j : Fin L.length)
    (k : Fin (L.eraseIdx j.val).length) :
    (L.eraseIdx j.val).get k = L.get (wkErasePositionEquiv L j k).val := by
  change (L.eraseIdx j.val)[k.val] = L[(wkErasePosition L j k).val.val]
  by_cases h : k.val < j.val
  · rw [List.getElem_eraseIdx_of_lt k.isLt h]
    have hval : (wkErasePosition L j k).val.val = k.val := if_pos h
    exact congrArg (fun i : Fin L.length => L.get i) (Fin.ext hval.symm)
  · rw [List.getElem_eraseIdx_of_ge k.isLt (Nat.le_of_not_gt h)]
    have hval : (wkErasePosition L j k).val.val = k.val+1 := if_neg h
    exact congrArg (fun i : Fin L.length => L.get i) (Fin.ext hval.symm)

#print axioms wkErasePosition_get
end Green17.SymmetricChaos
