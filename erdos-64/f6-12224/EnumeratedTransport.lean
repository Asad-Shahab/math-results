import MixedWitness

namespace EG64

/-- A duplicate-free, exhaustive list supplies the stock-Lean transport to Fin. -/
noncomputable def FinTransport.ofList {A : Type} {N : Nat}
    (l : List A) (hLen : l.length = N) (hNodup : l.Nodup)
    (hAll : ∀ a, a ∈ l) : FinTransport A N := by
  classical
  have hidx (a : A) : l.idxOf a < l.length :=
    List.idxOf_lt_length_iff.mpr (hAll a)
  let enc (a : A) : Fin N := ⟨l.idxOf a, hLen ▸ hidx a⟩
  let dec (i : Fin N) : A := l[i.val]'(hLen.symm ▸ i.isLt)
  have decEnc (a : A) : dec (enc a) = a := List.getElem_idxOf (hidx a)
  refine ⟨enc, dec, ?_, decEnc⟩
  intro i
  apply Fin.eq_of_val_eq
  exact List.Nodup.getElem_inj hNodup |>.mp (decEnc (dec i))

#print axioms FinTransport.ofList
end EG64
