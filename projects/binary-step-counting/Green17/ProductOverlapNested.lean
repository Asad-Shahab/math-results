module
public import Green17.ProductOverlapMask

/-! Pointwise composition and conditional overlap improvement for
a second restriction inside the first mask. -/
public section
open scoped BigOperators
namespace Green17

@[expose] def maskKeepEquiv {I : Type*} (p q : I → Prop)
    (hpq : ∀ i, q i → p i) : {i : {j // p j} // q i.val} ≃ {i // q i} where
  toFun i := ⟨i.val.val,i.property⟩
  invFun i := ⟨⟨i.val,hpq i.val i.property⟩,i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Outside letters for q are the already exposed letters outside p and
the freshly exposed letters inside p but outside q. -/
@[expose] def maskComposeOutside {I S : Type*} (p q : I → Prop) [DecidablePred p]
    (a : {i : I // ¬p i} → S) (b : {i : {j // p j} // ¬q i.val} → S) :
    {i : I // ¬q i} → S :=
  fun i => if h : p i.val then b ⟨⟨i.val,h⟩,i.property⟩ else a ⟨i.val,h⟩

theorem maskSlice_nested {I S : Type*} (p q : I → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ i, q i → p i) (f : (I → S) → ℂ)
    (a : {i : I // ¬p i} → S) (b : {i : {j // p j} // ¬q i.val} → S)
    (x : {i : I // q i} → S) :
    maskSlice (fun i : {j // p j} => q i.val) (maskSlice p f a) b
      ((wordReindex (maskKeepEquiv p q hpq)).symm x) =
    maskSlice q f (maskComposeOutside p q a b) x := by
  unfold maskSlice
  congr 1
  funext i
  by_cases hp : p i
  · by_cases hq : q i
    · simp [hp,hq,maskKeepEquiv]
    · simp [hp,hq,maskComposeOutside]
  · have hq : ¬q i := fun h => hp (hpq i h)
    simp [hp,hq,maskComposeOutside]

theorem wordProductOverlapSq_le_nestedMaskSlice {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (p q : I → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ i, q i → p i)
    (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) (h1 : ∀ i, ∑ a, w i a = 1)
    (a : {i : I // ¬p i} → S) :
    wordProductOverlapSq (fun i : {i : I // p i} => w i.val) (maskSlice p f a) ≤
      ∑ b : {i : {j // p j} // ¬q i.val} → S,
        (∏ i, w i.val.val (b i)) *
          wordProductOverlapSq (fun i : {i : I // q i} => w i.val)
            (maskSlice q f (maskComposeOutside p q a b)) := by
  let p' : {i : I // p i} → Prop := fun i => q i.val
  have H := wordProductOverlapSq_le_maskSlice p'
    (fun i => w i.val) (maskSlice p f a) (fun i => hw i.val) (fun i => h1 i.val)
  refine H.trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  let E := maskKeepEquiv p q hpq
  symm
  have he (i : {i : I // q i}) : (E.symm i).val.val = i.val := rfl
  have hs := maskSlice_nested p q hpq f a b
  simpa only [p', E, he, hs] using
    (wordProductOverlapSq_reindex E (fun i => w i.val.val)
      (maskSlice (fun i : {i : I // p i} => q i.val) (maskSlice p f a) b))

end Green17
#print axioms Green17.maskSlice_nested
#print axioms Green17.wordProductOverlapSq_le_nestedMaskSlice
