module
public import Green17.ProductOverlapNested

/-! Monotonicity of the expected optimal squared product overlap under
a stricter mask, and hence under coupled random masks. -/
public section
open scoped BigOperators
namespace Green17

@[expose] def maskOutsideIndexEquiv {I : Type*}
    (p q : I → Prop) [DecidablePred p] (hpq : ∀ i, q i → p i) :
    {i : I // ¬p i} ⊕ {i : {j // p j} // ¬q i.val} ≃ {i : I // ¬q i} where
  toFun := Sum.elim (fun i => ⟨i.val, fun h => i.property (hpq i.val h)⟩)
    (fun i => ⟨i.val.val,i.property⟩)
  invFun i := if h : p i.val then Sum.inr ⟨⟨i.val,h⟩,i.property⟩
    else Sum.inl ⟨i.val,h⟩
  left_inv i := by
    cases i with
    | inl i => simp [i.property]
    | inr i => simp [i.val.property]
  right_inv i := by
    by_cases h : p i.val <;> simp [h]

@[expose] def maskOutsideWordEquiv {I S : Type*}
    (p q : I → Prop) [DecidablePred p] (hpq : ∀ i, q i → p i) :
    (({i : I // ¬p i} → S) × ({i : {j // p j} // ¬q i.val} → S)) ≃
      ({i : I // ¬q i} → S) :=
  (Equiv.sumArrowEquivProdArrow _ _ S).symm.trans (wordReindex (maskOutsideIndexEquiv p q hpq))

theorem maskOutsideWordEquiv_apply {I S : Type*}
    (p q : I → Prop) [DecidablePred p] (hpq : ∀ i, q i → p i)
    (a : {i : I // ¬p i} → S) (b : {i : {j // p j} // ¬q i.val} → S) :
    maskOutsideWordEquiv p q hpq (a,b) = maskComposeOutside p q a b := by
  funext i
  by_cases h : p i.val <;>
    simp [maskOutsideWordEquiv, maskOutsideIndexEquiv, maskComposeOutside, h]

/-- Marking the two disjoint frozen blocks separately leaves the exact
independent product expectation unchanged. -/
theorem maskOutside_sum_compose {I S R : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [CommSemiring R] (p q : I → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ i, q i → p i) (w : I → S → R) (F : ({i : I // ¬q i} → S) → R) :
    (∑ a : {i : I // ¬p i} → S, (∏ i, w i.val (a i)) *
      (∑ b : {i : {j // p j} // ¬q i.val} → S, (∏ i, w i.val.val (b i)) *
        F (maskComposeOutside p q a b))) =
      ∑ z : {i : I // ¬q i} → S, (∏ i, w i.val (z i)) * F z := by
  let E := maskOutsideIndexEquiv p q hpq
  let T : (({i : I // ¬p i} → S) × ({i : {j // p j} // ¬q i.val} → S)) → R := fun ab =>
    ((∏ i, w i.val (ab.1 i)) * (∏ i, w i.val.val (ab.2 i))) *
      F (maskComposeOutside p q ab.1 ab.2)
  have ht : (∑ a : {i : I // ¬p i} → S, (∏ i, w i.val (a i)) *
      (∑ b : {i : {j // p j} // ¬q i.val} → S, (∏ i, w i.val.val (b i)) *
        F (maskComposeOutside p q a b))) = ∑ ab, T ab := by
    rw [Fintype.sum_prod_type]
    simp only [T, Finset.mul_sum, mul_assoc]
  rw [ht]
  apply Fintype.sum_equiv (maskOutsideWordEquiv p q hpq)
  rintro ⟨a,b⟩
  rw [maskOutsideWordEquiv_apply]
  dsimp only [T]
  congr 1
  symm
  calc
    _ = ∏ j, w (E j).val (maskComposeOutside p q a b (E j)) := by
      apply Fintype.prod_equiv E.symm
      intro j
      simp
    _ = _ := by
      rw [Fintype.prod_sum_type]
      congr 1
      · apply Finset.prod_congr rfl
        intro i _
        simp [E,maskOutsideIndexEquiv,maskComposeOutside,i.property]
      · apply Finset.prod_congr rfl
        intro i _
        simp [E,maskOutsideIndexEquiv,maskComposeOutside,i.val.property]

@[expose] noncomputable def maskExpectedOverlapSq {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (p : I → Prop) [DecidablePred p]
    (w : I → S → ℝ) (f : (I → S) → ℂ) : ℝ :=
  ∑ a : {i : I // ¬p i} → S, (∏ i, w i.val (a i)) *
    wordProductOverlapSq (fun i : {i : I // p i} => w i.val) (maskSlice p f a)

theorem maskExpectedOverlapSq_anti {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (p q : I → Prop) [DecidablePred p] [DecidablePred q] (hpq : ∀ i, q i → p i)
    (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) (h1 : ∀ i, ∑ a, w i a = 1) :
    maskExpectedOverlapSq p w f ≤ maskExpectedOverlapSq q w f := by
  unfold maskExpectedOverlapSq
  rw [← maskOutside_sum_compose p q hpq w]
  apply Finset.sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_left
    (wordProductOverlapSq_le_nestedMaskSlice p q hpq w f hw h1 a)
    (Finset.prod_nonneg fun i _ => hw i.val _)

/-- Any coupling supported on pairs of nested kept masks gives the
corresponding expectation inequality, even for zero-mass samples. -/
theorem maskExpectedOverlapSq_anti_coupled {I S Z : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [Fintype Z]
    (p q : Z → I → Prop) [∀ z, DecidablePred (p z)] [∀ z, DecidablePred (q z)]
    (m : Z → ℝ) (hm : ∀ z, 0 ≤ m z)
    (hpq : ∀ z, 0 < m z → ∀ i, q z i → p z i)
    (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) (h1 : ∀ i, ∑ a, w i a = 1) :
    (∑ z, m z * maskExpectedOverlapSq (p z) w f) ≤
      ∑ z, m z * maskExpectedOverlapSq (q z) w f := by
  apply Finset.sum_le_sum
  intro z _
  rcases (hm z).eq_or_lt with h | h
  · simp [← h]
  · exact mul_le_mul_of_nonneg_left
      (maskExpectedOverlapSq_anti (p z) (q z) (hpq z h) w f hw h1) (hm z)

end Green17
#print axioms Green17.maskOutside_sum_compose
#print axioms Green17.maskExpectedOverlapSq_anti
#print axioms Green17.maskExpectedOverlapSq_anti_coupled
