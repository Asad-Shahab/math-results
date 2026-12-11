module
public import Green17.OptionTailComposition

/-! A tail that freezes one whole block is exactly a raw word on that
block together with a Bernoulli restriction on the other. -/
public section
open scoped BigOperators
namespace Green17

@[expose] def blockTailOption {I S : Type*} [DecidableEq I] (m : Finset I)
    (a : {i : I // i ∉ m} → S) (b : ↥m → Option S) : I → Option S :=
  fun i => if h : i ∈ m then b ⟨i,h⟩ else some (a ⟨i,h⟩)

theorem blockTailOption_isNone {I S : Type*} [DecidableEq I] (m : Finset I)
    (a : {i : I // i ∉ m} → S) (b : ↥m → Option S) (i : I) :
    (blockTailOption m a b i).isNone = true ↔ ∃ h : i ∈ m, (b ⟨i,h⟩).isNone = true := by
  by_cases h : i ∈ m <;> simp [blockTailOption,h]

@[expose] def blockTailEquiv {I S : Type*} [DecidableEq I] (m : Finset I)
    (a : {i : I // i ∉ m} → S) (b : ↥m → Option S) :
    HalfActive b ≃ HalfActive (blockTailOption m a b) where
  toFun i := ⟨i.val.val,(blockTailOption_isNone m a b i.val.val).2 ⟨i.val.property,i.property⟩⟩
  invFun i := ⟨⟨i.val,((blockTailOption_isNone m a b i.val).1 i.property).choose⟩,
    ((blockTailOption_isNone m a b i.val).1 i.property).choose_spec⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem halfActiveSlice_blockTail {I S : Type*} [DecidableEq I]
    (m : Finset I) (a : {i : I // i ∉ m} → S) (b : ↥m → Option S)
    (f : (I → S) → ℂ) (x : HalfActive (blockTailOption m a b) → S) :
    halfActiveSlice b (sliceMask m a f) ((wordReindex (blockTailEquiv m a b)).symm x) =
      halfActiveSlice (blockTailOption m a b) f x := by
  unfold halfActiveSlice maskSlice sliceMask
  apply congrArg f
  funext i
  change (if h : i ∈ m then _ else a ⟨i,h⟩) =
    if h : (blockTailOption m a b i).isNone = true then x ⟨i,h⟩ else _
  by_cases hi : i ∈ m
  · rw [dite_eq_left hi]
    let j : ↥m := ⟨i,hi⟩
    have hV : blockTailOption m a b i = b j := by simp [blockTailOption,hi,j]
    change (if h : (b j).isNone = true then _ else _) = _
    by_cases hj : (b j).isNone = true
    · have hP : (blockTailOption m a b i).isNone = true := by rwa [hV]
      rw [dite_eq_left hj,dite_eq_left hP]
      rfl
    · have hP : ¬(blockTailOption m a b i).isNone = true := by rwa [hV]
      rw [dite_eq_right hj,dite_eq_right hP]
      cases hs : b j with
      | none => exact (hj (by simp [hs])).elim
      | some z =>
        exact (optionOutsideLetter_of_some hj hs).trans
          (optionOutsideLetter_of_some hP (hV.trans hs)).symm
  · have hv : blockTailOption m a b i = some (a ⟨i,hi⟩) := by simp [blockTailOption,hi]
    have hP : ¬(blockTailOption m a b i).isNone = true := by simp [hv]
    rw [dite_eq_right hi,dite_eq_right hP]
    exact (optionOutsideLetter_of_some hP hv).symm

theorem optionWordOverlapSq_blockTail {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (w : I → S → ℝ) (f : (I → S) → ℂ)
    (m : Finset I) (a : {i : I // i ∉ m} → S) (b : ↥m → Option S) :
    optionWordOverlapSq w f (blockTailOption m a b) =
      optionWordOverlapSq (fun i : ↥m => w i.val) (sliceMask m a f) b := by
  let e := blockTailEquiv m a b
  have hr (x : HalfActive (blockTailOption m a b) → S) := halfActiveSlice_blockTail m a b f x
  unfold optionWordOverlapSq
  rw [← funext hr]
  exact wordProductOverlapSq_reindex e (fun i => w i.val.val) (halfActiveSlice b (sliceMask m a f))

end Green17
#print axioms Green17.halfActiveSlice_blockTail
#print axioms Green17.optionWordOverlapSq_blockTail
