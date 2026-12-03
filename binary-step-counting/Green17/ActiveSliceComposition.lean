module
public import Green17.HalfActionTracking
public import Green17.HalfActionSwapStep

/-! The local kept subtype is canonically the active part of the new
ambient memory, and both representations restrict the original identically. -/
public section
open scoped BigOperators
namespace Green17

abbrev HalfActive {I S : Type*} (o : I → Option S) := {i : I // (o i).isNone = true}

@[expose] def halfActiveAction {I S : Type*} (o : I → Option S) (a : HalfAction I S) :
    HalfAction (HalfActive o) S := fun i => a i.val

@[expose] def halfActiveOutcome {I S : Type*} [Fintype I]
    (o : I → Option S) (a : HalfAction I S) : FinsetRestriction (HalfActive o) S :=
  asFinsetRestriction (oneHalfRestriction (halfActiveAction o a))

theorem halfRemember_isNone {I S : Type*} (o : I → Option S) (a : HalfAction I S) (i : I) :
    (halfRemember o a i).isNone = true ↔ (o i).isNone = true ∧ (a i).1 = true := by
  cases h : o i <;> cases hb : (a i).1 <;> simp [halfRemember,h,hb]

theorem halfActiveOutcome_mem {I S : Type*} [Fintype I]
    (o : I → Option S) (a : HalfAction I S) (i : HalfActive o) :
    i ∈ (halfActiveOutcome o a).1 ↔ (a i.val).1 = true := by
  change i ∈ boolKeptFinset _ ↔ _
  rw [mem_boolKeptFinset]
  change (if (a i.val).1 then (none : Option S) else some (a i.val).2).isNone = true ↔ _
  cases h : (a i.val).1 <;> simp

@[expose] def halfActiveStepEquiv {I S : Type*} [Fintype I]
    (o : I → Option S) (a : HalfAction I S) :
    ↥(halfActiveOutcome o a).1 ≃ HalfActive (halfRemember o a) where
  toFun x := ⟨x.val.val, (halfRemember_isNone o a x.val.val).2
    ⟨x.val.property,(halfActiveOutcome_mem o a x.val).1 x.property⟩⟩
  invFun x := ⟨⟨x.val, ((halfRemember_isNone o a x.val).1 x.property).1⟩,
    (halfActiveOutcome_mem o a _).2 ((halfRemember_isNone o a x.val).1 x.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem halfActiveOutcome_letter {I S : Type*} [Fintype I]
    (o : I → Option S) (a : HalfAction I S)
    (i : {i : HalfActive o // i ∉ (halfActiveOutcome o a).1}) :
    (halfActiveOutcome o a).2 i = (a i.val.val).2 := by
  have h : (a i.val.val).1 ≠ true := fun ht => i.property ((halfActiveOutcome_mem o a _).2 ht)
  apply optionOutsideLetter_of_some
  change (if (a i.val.val).1 then (none : Option S) else some (a i.val.val).2) = _
  rw [ite_eq_right h]

@[expose] def halfActiveSlice {I S : Type*} (o : I → Option S)
    (f : (I → S) → ℂ) : (HalfActive o → S) → ℂ :=
  maskSlice (fun i => (o i).isNone = true) f (optionAsRestriction o).2

theorem halfActiveSlice_step {I S : Type*} [Fintype I] [DecidableEq I]
    (o : I → Option S) (a : HalfAction I S) (f : (I → S) → ℂ)
    (x : HalfActive (halfRemember o a) → S) :
    sliceMask (halfActiveOutcome o a).1 (halfActiveOutcome o a).2 (halfActiveSlice o f)
      ((wordReindex (halfActiveStepEquiv o a)).symm x) =
      halfActiveSlice (halfRemember o a) f x := by
  unfold halfActiveSlice maskSlice sliceMask
  apply congrArg f
  funext i
  cases ho : o i with
  | some z =>
    have hw : halfRemember o a i = some z := by simp [halfRemember,ho]
    have hol : ¬(o i).isNone = true := by simp [ho]
    have hwr : ¬(halfRemember o a i).isNone = true := by simp [hw]
    rw [dite_eq_right hol,dite_eq_right hwr]
    exact (optionOutsideLetter_of_some hol ho).trans (optionOutsideLetter_of_some hwr hw).symm
  | none =>
    have hol : (o i).isNone = true := by simp [ho]
    rw [dite_eq_left hol]
    let j : HalfActive o := ⟨i,hol⟩
    change (if h : j ∈ (halfActiveOutcome o a).1 then _ else (halfActiveOutcome o a).2 ⟨j,h⟩) = _
    by_cases hb : (a i).1 = true
    · have hm : j ∈ (halfActiveOutcome o a).1 := (halfActiveOutcome_mem o a j).2 hb
      have hr : (halfRemember o a i).isNone = true := (halfRemember_isNone o a i).2 ⟨hol,hb⟩
      rw [dite_eq_left hm,dite_eq_left hr]
      rfl
    · have hm : j ∉ (halfActiveOutcome o a).1 := fun h => hb ((halfActiveOutcome_mem o a j).1 h)
      have hr : ¬(halfRemember o a i).isNone = true := fun h => hb ((halfRemember_isNone o a i).1 h).2
      have hh : halfRemember o a i = some (a i).2 := by simp [halfRemember,ho,hb]
      rw [dite_eq_right hm,dite_eq_right hr]
      exact (halfActiveOutcome_letter o a ⟨j,hm⟩).trans (optionOutsideLetter_of_some hr hh).symm

end Green17
#print axioms Green17.halfActiveOutcome_letter
#print axioms Green17.halfActiveSlice_step
