module
public import Green17.OptionTailComposition

/-! Bernoulli overlap is independent of coordinate names. -/
public section
open scoped BigOperators
namespace Green17

@[expose] def activeReindexEquiv {I J S : Type*} (e : I ≃ J) (o : I → Option S) :
    HalfActive o ≃ HalfActive (wordReindex e o) where
  toFun x := ⟨e x.val,by simpa only [wordReindex_apply,Equiv.symm_apply_apply] using x.property⟩
  invFun x := ⟨e.symm x.val,x.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)

theorem halfActiveSlice_reindex {I J S : Type*} (e : I ≃ J) (o : I → Option S)
    (f : (I → S) → ℂ) (y : HalfActive (wordReindex e o) → S) :
    halfActiveSlice (wordReindex e o) (fun x => f ((wordReindex e).symm x)) y =
      halfActiveSlice o f ((wordReindex (activeReindexEquiv e o)).symm y) := by
  unfold halfActiveSlice maskSlice
  apply congrArg f
  funext i
  let j := e i
  have ho : wordReindex e o j = o i := by simp [j]
  change (if hp : (wordReindex e o j).isNone = true then _ else _) =
    (if hq : (o i).isNone = true then _ else _)
  by_cases h0 : (o i).isNone = true
  · have h1 : (wordReindex e o j).isNone = true := by rwa [ho]
    rw [dite_eq_left h0, dite_eq_left h1]
    rfl
  · have h1 : ¬(wordReindex e o j).isNone = true := by rwa [ho]
    rw [dite_eq_right h0, dite_eq_right h1]
    have ha {a b : Option S} (h : a=b) (ha : ¬a.isNone = true) (hb : ¬b.isNone = true) :
        optionOutsideLetter a ha = optionOutsideLetter b hb := by subst b; rfl
    exact ha ho h1 h0

theorem optionWordOverlapSq_reindex {I J S : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype S]
    (e : I ≃ J) (w : I → S → ℝ) (f : (I → S) → ℂ) (o : I → Option S) :
    optionWordOverlapSq (fun j => w (e.symm j)) (fun x => f ((wordReindex e).symm x)) (wordReindex e o) =
      optionWordOverlapSq w f o := by
  unfold optionWordOverlapSq
  rw [funext (halfActiveSlice_reindex e o f)]
  exact wordProductOverlapSq_reindex (activeReindexEquiv e o) (fun i => w i.val) (halfActiveSlice o f)

theorem bernoulliMaskOverlapSq_reindex {I J S : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype S]
    (e : I ≃ J) (w : I → S → ℝ) (f : (I → S) → ℂ) (k : ℝ) :
    bernoulliMaskOverlapSq k (fun j => w (e.symm j)) (fun x => f ((wordReindex e).symm x)) =
      bernoulliMaskOverlapSq k w f := by
  rw [bernoulliMaskOverlapSq_eq_optionSum,bernoulliMaskOverlapSq_eq_optionSum]
  symm
  apply Fintype.sum_equiv (wordReindex e)
  intro o
  rw [optionWordOverlapSq_reindex e w f o]
  have h := wordReindex_prod e (fun i => halfOutputMass (w i) k) o
  rw [h]

end Green17
#print axioms Green17.bernoulliMaskOverlapSq_reindex
