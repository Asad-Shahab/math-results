module
public import Green17.BlockTailLaw

/-! Conditional on a fixed history and its initial coloring, one selected
side is thinned at p and the other is filled with fresh independent letters. -/
public section
open scoped BigOperators
namespace Green17

theorem coloredTail_active_outcome {I S : Type*} [DecidableEq I]
    (o : I → Option S) (m : Finset (HalfActive o)) (color : I → Bool) (side : Bool)
    (hcolor : ∀ i : HalfActive o, i ∈ m ↔ color i.val = side)
    (z : I → Bool × S) :
    (fun i => coloredTailApply side (o i) (color i,z i)) =
      optionMerge o (fun i => if color i = side then symbolOption (z i) else some (z i).2) := by
  funext i
  cases ho : o i with
  | some r => simp [coloredTailApply,optionMerge,ho]
  | none =>
    by_cases hc : color i = side <;> cases hb : (z i).1 <;>
      simp [coloredTailApply,optionMerge,symbolOption,ho,hc,hb]

theorem coloredTail_expectedOverlapSq {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (o : I → Option S) (m : Finset (HalfActive o)) (color : I → Bool) (side : Bool)
    (hcolor : ∀ i : HalfActive o, i ∈ m ↔ color i.val = side)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (p : ℝ) (h1 : ∀ i, ∑ x, w i x = 1) :
    let v (i : HalfActive o) := w i.val
    let g := halfActiveSlice o f
    (∑ z : I → Bool × S, (∏ i, biasedSymbolMass (w i) p (z i)) *
      optionWordOverlapSq w f (fun i => coloredTailApply side (o i) (color i,z i))) =
      ∑ a : {i : HalfActive o // i ∉ m} → S, outsideWeight m v a *
        bernoulliMaskOverlapSq p (fun i : ↥m => v i.val) (sliceMask m a g) := by
  dsimp only
  let v (i : HalfActive o) := w i.val
  let g := halfActiveSlice o f
  have hloc (z : I → Bool × S) :
      optionTailOnActive o (fun i => if color i = side then symbolOption (z i) else some (z i).2) =
      blockOptionOfSymbols m (fun i => z i.val) := by
    funext i
    change (if color i.val = side then symbolOption (z i.val) else some (z i.val).2) =
      (if i ∈ m then symbolOption (z i.val) else some (z i.val).2)
    by_cases h : i ∈ m
    · simp [h,(hcolor i).1 h]
    · have hc : color i.val ≠ side := fun e => h ((hcolor i).2 e)
      simp [h,hc]
  simp_rw [coloredTail_active_outcome o m color side hcolor, optionWordOverlapSq_merge, hloc]
  rw [productWord_sum_marginal (fun i => (o i).isNone = true) (fun i => biasedSymbolMass (w i) p)
    (fun i => biasedSymbolMass_total (w i) p (h1 i))
    (fun z => optionWordOverlapSq v g (blockOptionOfSymbols m z))]
  exact blockTail_symbols_expectedOverlap m v g p (fun i => h1 i.val)

end Green17
#print axioms Green17.coloredTail_expectedOverlapSq
