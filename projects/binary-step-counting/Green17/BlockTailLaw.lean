module
public import Green17.BlockTailComposition

/-! Conditional law of the fresh coins and letters, after fixing the
history and the initial colors. Outside the selected color only fresh
letters matter, and inside it the continuation is ordinary Bernoulli. -/
public section
open scoped BigOperators
namespace Green17
open Classical

theorem productWord_sum_split {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (m : Finset I) (w : I → A → ℝ) (F : (I → A) → ℝ) :
    (∑ z : I → A, (∏ i, w i (z i)) * F z) =
      ∑ a : {i : I // i ∉ m} → A, (∏ i, w i.val (a i)) *
        ∑ b : ↥m → A, (∏ i, w i.val (b i)) * F ((maskWords m).symm (b,a)) := by
  let H (p : ({i : I // i ∉ m} → A) × (↥m → A)) :=
    ((∏ i, w i.val (p.1 i)) * (∏ i, w i.val (p.2 i))) * F ((maskWords m).symm (p.2,p.1))
  calc
    _ = ∑ p, H p := by
      apply Fintype.sum_equiv ((maskWords m).trans (Equiv.prodComm _ _))
      intro z
      change _ = ((∏ i : {i : I // i ∉ m}, w i.val ((maskWords m z).2 i)) *
        (∏ i : ↥m, w i.val ((maskWords m z).1 i))) *
          F ((maskWords m).symm ((maskWords m z).1,(maskWords m z).2))
      have hz : ((maskWords m z).1,(maskWords m z).2) = maskWords m z := rfl
      rw [hz,Equiv.symm_apply_apply,mul_comm (∏ i : {i : I // i ∉ m}, _),
        maskWords_product_weight m w z]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [H,Finset.mul_sum,mul_assoc]

@[expose] noncomputable def biasedSymbolMass {S : Type*} (w : S → ℝ) (p : ℝ)
    (a : Bool × S) : ℝ := (if a.1 then p else 1-p)*w a.2

@[expose] def symbolOption {S : Type*} (a : Bool × S) : Option S :=
  if a.1 then none else some a.2

theorem biasedSymbolMass_total {S : Type*} [Fintype S]
    (w : S → ℝ) (p : ℝ) (h1 : ∑ x, w x = 1) : ∑ b, biasedSymbolMass w p b = 1 := by
  simp [biasedSymbolMass,Fintype.sum_prod_type,← Finset.mul_sum,h1]

theorem biasedSymbolMass_letter {S : Type*} [Fintype S] [DecidableEq S]
    (w : S → ℝ) (p : ℝ) (x : S) :
    (∑ b : Bool × S, if b.2 = x then biasedSymbolMass w p b else 0) = w x := by
  simp [biasedSymbolMass,Fintype.sum_prod_type]
  ring

theorem biasedSymbolMass_option {S : Type*} [Fintype S] [DecidableEq S]
    (w : S → ℝ) (p : ℝ) (h1 : ∑ x, w x = 1) (a : Option S) :
    (∑ b : Bool × S, if symbolOption b = a then biasedSymbolMass w p b else 0) =
      halfOutputMass w p a := by
  cases a <;> simp [biasedSymbolMass,symbolOption,Fintype.sum_prod_type,halfOutputMass,
    ← Finset.mul_sum,h1]

@[expose] def blockOptionOfSymbols {I S : Type*} [DecidableEq I] (m : Finset I)
    (z : I → Bool × S) : I → Option S :=
  fun i => if i ∈ m then symbolOption (z i) else some (z i).2

theorem blockOptionOfSymbols_maskWords {I S : Type*} [DecidableEq I] (m : Finset I)
    (a : {i : I // i ∉ m} → Bool × S) (b : ↥m → Bool × S) :
    blockOptionOfSymbols m ((maskWords m).symm (b,a)) =
      blockTailOption m (fun i => (a i).2) (fun i => symbolOption (b i)) := by
  funext i
  by_cases hi : i ∈ m <;> simp [blockOptionOfSymbols,blockTailOption,maskWords,hi]

theorem blockTail_symbols_expectation {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S]
    (m : Finset I) (w : I → S → ℝ) (p : ℝ) (h1 : ∀ i, ∑ x, w i x = 1)
    (F : (I → Option S) → ℝ) :
    (∑ z : I → Bool × S, (∏ i, biasedSymbolMass (w i) p (z i)) * F (blockOptionOfSymbols m z)) =
      ∑ a : {i : I // i ∉ m} → S, outsideWeight m w a *
        ∑ b : ↥m → Option S, (∏ i, halfOutputMass (w i.val) p (b i)) *
          F (blockTailOption m a b) := by
  rw [productWord_sum_split m (fun i => biasedSymbolMass (w i) p) (fun z => F (blockOptionOfSymbols m z))]
  simp_rw [blockOptionOfSymbols_maskWords]
  have hInside (a : {i : I // i ∉ m} → S) :
      (∑ b : ↥m → Bool × S, (∏ i, biasedSymbolMass (w i.val) p (b i)) *
        F (blockTailOption m a (fun i => symbolOption (b i)))) =
        ∑ b : ↥m → Option S, (∏ i, halfOutputMass (w i.val) p (b i)) * F (blockTailOption m a b) := by
    rw [productWord_sum_pushforward (fun _ : ↥m => symbolOption)
      (fun i => biasedSymbolMass (w i.val) p) (fun b => F (blockTailOption m a b))]
    simp only [biasedSymbolMass_option _ _ (h1 _)]
  simp_rw [hInside]
  rw [productWord_sum_pushforward (fun (_ : {i : I // i ∉ m}) (a : Bool × S) => a.2)
    (fun i => biasedSymbolMass (w i.val) p) (fun a =>
      ∑ b : ↥m → Option S, (∏ i, halfOutputMass (w i.val) p (b i)) * F (blockTailOption m a b))]
  simp only [biasedSymbolMass_letter,outsideWeight]

theorem blockTail_symbols_expectedOverlap {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ)
    (p : ℝ) (h1 : ∀ i, ∑ x, w i x = 1) :
    (∑ z : I → Bool × S, (∏ i, biasedSymbolMass (w i) p (z i)) *
      optionWordOverlapSq w f (blockOptionOfSymbols m z)) =
      ∑ a : {i : I // i ∉ m} → S, outsideWeight m w a *
        bernoulliMaskOverlapSq p (fun i : ↥m => w i.val) (sliceMask m a f) := by
  rw [blockTail_symbols_expectation m w p h1 (optionWordOverlapSq w f)]
  simp_rw [optionWordOverlapSq_blockTail,bernoulliMaskOverlapSq_eq_optionSum]

end Green17
#print axioms Green17.blockTail_symbols_expectation
#print axioms Green17.blockTail_symbols_expectedOverlap
