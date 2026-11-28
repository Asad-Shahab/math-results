module
public import Green17.SlotWitnessNet
public import Mathlib.Data.Fintype.EquivFin

/-! Uniformly pad a nonempty finite shortlist by repeating an existing
element. Empty lists are identified separately and receive only the dummy. -/
public section
namespace Green17
open Classical
variable {T : Type*}

@[expose] noncomputable def paddedShortlist {N : ℕ} (s : Finset T) (dummy : T) (i : Fin N) : T :=
  if hi : i.val < s.card then (s.equivFin.symm ⟨i.val,hi⟩).val
  else if hs : s.Nonempty then Classical.choose hs else dummy

theorem paddedShortlist_mem {N : ℕ} (s : Finset T) (dummy : T) (i : Fin N)
    (hs : s.Nonempty) : paddedShortlist s dummy i ∈ s := by
  unfold paddedShortlist
  split
  · exact Subtype.property _
  · exact Classical.choose_spec (show ∃ x, x ∈ s from hs)

theorem paddedShortlist_surj {N : ℕ} (s : Finset T) (dummy : T)
    (hN : s.card ≤ N) (a : T) (ha : a ∈ s) : ∃ i : Fin N, paddedShortlist s dummy i = a := by
  let j := s.equivFin ⟨a,ha⟩
  refine ⟨⟨j.val,j.isLt.trans_le hN⟩,?_⟩
  unfold paddedShortlist
  rw [dite_eq_left j.isLt]
  exact congrArg Subtype.val (s.equivFin.symm_apply_apply ⟨a,ha⟩)

theorem exists_slot_paddedShortlist {X : Type*} (s : X → Finset T) (dummy : T) (N : ℕ)
    (hN : ∀ x, (s x).card ≤ N) :
    ∃ L : X → Fin N → T, ∀ x a, a ∈ s x ↔ (s x).Nonempty ∧ ∃ i, L x i = a := by
  refine ⟨fun x => paddedShortlist (s x) dummy,?_⟩
  intro x a
  constructor
  · intro ha
    exact ⟨⟨a,ha⟩,paddedShortlist_surj _ _ (hN x) a ha⟩
  · rintro ⟨hs,i,rfl⟩
    exact paddedShortlist_mem _ _ _ hs

#print axioms exists_slot_paddedShortlist
end Green17
