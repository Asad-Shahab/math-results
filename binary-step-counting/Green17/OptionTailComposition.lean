module
public import Green17.ActiveSliceComposition
public import Green17.UncoloredTailWord

/-! Any independent tail restriction composes with the existing first
freeze record. The score is preserved by the canonical active reindex. -/
public section
open scoped BigOperators
namespace Green17

@[expose] def optionMerge {I S : Type*} (o b : I → Option S) : I → Option S :=
  fun i => (o i).or (b i)

@[expose] def optionTailOnActive {I S : Type*} (o b : I → Option S) :
    HalfActive o → Option S := fun i => b i.val

theorem optionMerge_isNone {I S : Type*} (o b : I → Option S) (i : I) :
    (optionMerge o b i).isNone = true ↔ (o i).isNone = true ∧ (b i).isNone = true := by
  cases ho : o i <;> simp [optionMerge,ho]

@[expose] def optionMergeEquiv {I S : Type*} (o b : I → Option S) :
    HalfActive (optionTailOnActive o b) ≃ HalfActive (optionMerge o b) where
  toFun j := ⟨j.val.val,(optionMerge_isNone o b j.val.val).2 ⟨j.val.property,j.property⟩⟩
  invFun j := ⟨⟨j.val,((optionMerge_isNone o b j.val).1 j.property).1⟩,
    ((optionMerge_isNone o b j.val).1 j.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem halfActiveSlice_optionMerge {I S : Type*}
    (o b : I → Option S) (f : (I → S) → ℂ) (x : HalfActive (optionMerge o b) → S) :
    halfActiveSlice (optionTailOnActive o b) (halfActiveSlice o f)
      ((wordReindex (optionMergeEquiv o b)).symm x) = halfActiveSlice (optionMerge o b) f x := by
  unfold halfActiveSlice maskSlice
  apply congrArg f
  funext i
  cases ho : o i with
  | some z =>
    have hw : optionMerge o b i = some z := by simp [optionMerge,ho]
    have hol : ¬(o i).isNone = true := by simp [ho]
    have hwr : ¬(optionMerge o b i).isNone = true := by simp [hw]
    rw [dite_eq_right hol,dite_eq_right hwr]
    exact (optionOutsideLetter_of_some hol ho).trans (optionOutsideLetter_of_some hwr hw).symm
  | none =>
    have hol : (o i).isNone = true := by simp [ho]
    rw [dite_eq_left hol]
    have hb : optionMerge o b i = b i := by simp [optionMerge,ho]
    by_cases hm : (b i).isNone = true
    · have hr : (optionMerge o b i).isNone = true := by rwa [hb]
      change (if h : (b i).isNone = true then _ else _) = _
      rw [dite_eq_left hm,dite_eq_left hr]
      rfl
    · have hr : ¬(optionMerge o b i).isNone = true := by rwa [hb]
      change (if h : (b i).isNone = true then _ else _) = _
      rw [dite_eq_right hm,dite_eq_right hr]
      cases hs : b i with
      | none => exact (hm (by simp [hs])).elim
      | some z =>
        exact (optionOutsideLetter_of_some hm hs).trans
          (optionOutsideLetter_of_some hr (hb.trans hs)).symm

@[expose] noncomputable def optionWordOverlapSq {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (w : I → S → ℝ) (f : (I → S) → ℂ)
    (o : I → Option S) : ℝ :=
  wordProductOverlapSq (fun i : HalfActive o => w i.val) (halfActiveSlice o f)

theorem optionWordOverlapSq_merge {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (w : I → S → ℝ) (f : (I → S) → ℂ)
    (o b : I → Option S) :
    optionWordOverlapSq w f (optionMerge o b) =
      optionWordOverlapSq (fun i : HalfActive o => w i.val) (halfActiveSlice o f) (optionTailOnActive o b) := by
  let e := optionMergeEquiv o b
  have hr (x : HalfActive (optionMerge o b) → S) :=
    halfActiveSlice_optionMerge o b f x
  unfold optionWordOverlapSq
  rw [← funext hr]
  exact wordProductOverlapSq_reindex e (fun i => w i.val.val)
    (halfActiveSlice (optionTailOnActive o b) (halfActiveSlice o f))

theorem bernoulliMaskOverlapSq_eq_optionSum {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (k : ℝ)
    (w : I → S → ℝ) (f : (I → S) → ℂ) :
    bernoulliMaskOverlapSq k w f =
      ∑ o : I → Option S, (∏ i, halfOutputMass (w i) k (o i)) *
        optionWordOverlapSq w f o := by
  classical
  rw [bernoulliMaskOverlapSq_eq_restrictionSum]
  symm
  apply Fintype.sum_equiv (optionRestrictionEquiv I S)
  intro o
  have H := halfOutputMass_restrictionAsOption w k (optionAsRestriction o)
  rw [restrictionAsOption_optionAsRestriction] at H
  rw [H]
  rfl

theorem optionMerge_expectedOverlapSq {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (k : ℝ)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (o : I → Option S)
    (h1 : ∀ i, ∑ x, w i x = 1) :
    (∑ b : I → Option S, (∏ i, halfOutputMass (w i) k (b i)) *
       optionWordOverlapSq w f (optionMerge o b)) =
      bernoulliMaskOverlapSq k (fun i : HalfActive o => w i.val) (halfActiveSlice o f) := by
  simp_rw [optionWordOverlapSq_merge]
  rw [bernoulliMaskOverlapSq_eq_optionSum]
  exact productWord_sum_marginal (fun i => (o i).isNone = true) (fun i => halfOutputMass (w i) k)
    (fun i => halfOutputMass_total (w i) k (h1 i)) _

end Green17
#print axioms Green17.halfActiveSlice_optionMerge
#print axioms Green17.optionMerge_expectedOverlapSq
