module
public import Green17.OneSidedSchmidt

/-! Exact multiplicativity of swap energy across disjoint function factors. -/
public section
open scoped BigOperators
namespace Green17

theorem swapAverage_const_mul {I S : Type*} [Fintype I] [DecidableEq I]
    (f : ((I → S) × (I → S)) → ℂ) (c : ℂ) (p : (I → S) × (I → S)) :
    swapAverage (fun q => c*f q) p = c*swapAverage f p := by
  unfold swapAverage
  rw [← Finset.mul_sum]
  ring

/-- The projected rank-one pair of a separated test factors into two
independent projected pairs. -/
theorem swapAverage_tensor_word {I J S : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (f : (I → S) → ℂ) (g : (J → S) → ℂ)
    (p : ((I ⊕ J) → S) × ((I ⊕ J) → S)) :
    let H (x : I ⊕ J → S) := f (fun i => x (Sum.inl i)) * g (fun j => x (Sum.inr j))
    swapAverage (fun q => H q.1 * H q.2) p =
      swapAverage (fun q => f q.1*f q.2) (sumWordPairs I J S p).1 *
      swapAverage (fun q => g q.1*g q.2) (sumWordPairs I J S p).2 := by
  dsimp only
  let F (q : (I → S) × (I → S)) := f q.1*f q.2
  let G (q : (J → S) × (J → S)) := g q.1*g q.2
  have hfun : (fun q : ((I ⊕ J) → S) × ((I ⊕ J) → S) =>
      (f (fun i => q.1 (Sum.inl i)) * g (fun j => q.1 (Sum.inr j))) *
      (f (fun i => q.2 (Sum.inl i)) * g (fun j => q.2 (Sum.inr j)))) =
      fun q => F (sumWordPairs I J S q).1 * G (sumWordPairs I J S q).2 := by
    funext q
    simp only [F,G,sumWordPairs,rectPairEquiv,Equiv.trans_apply,Equiv.prodCongr_apply,
      Prod.map_fst,Prod.map_snd,Equiv.coe_fn_mk]
    have h₁ (x : I ⊕ J → S) : (Equiv.sumArrowEquivProdArrow I J S x).1 =
      (fun i => x (Sum.inl i)) := rfl
    have h₂ (x : I ⊕ J → S) : (Equiv.sumArrowEquivProdArrow I J S x).2 =
      (fun j => x (Sum.inr j)) := rfl
    simp only [h₁,h₂]
    ring
  rw [hfun, swapAverage_sum_coordinates (fun q r => F q*G r) p]
  simp_rw [swapAverage_const_mul]
  have haux :
      (fun q => F q * swapAverage G (sumWordPairs I J S p).2) =
      fun q => swapAverage G (sumWordPairs I J S p).2 * F q := by
    funext q
    ring
  rw [haux, swapAverage_const_mul]
  change _ = swapAverage F (sumWordPairs I J S p).1 * swapAverage G (sumWordPairs I J S p).2
  ring

theorem wordSwapEnergy_tensor_word {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] (w : I ⊕ J → S → ℝ)
    (f : (I → S) → ℂ) (g : (J → S) → ℂ) :
    let H (x : I ⊕ J → S) := f (fun i => x (Sum.inl i)) * g (fun j => x (Sum.inr j))
    wordSwapEnergy w H H =
      wordSwapEnergy (fun i => w (Sum.inl i)) f f * wordSwapEnergy (fun j => w (Sum.inr j)) g g := by
  dsimp only
  rw [wordSwapEnergy_eq_gram_sq, wordSwapEnergy_eq_gram_sq, wordSwapEnergy_eq_gram_sq, Finset.sum_mul_sum]
  let U := coordinatePairMass (fun i : I => w (Sum.inl i))
  let V := coordinatePairMass (fun j : J => w (Sum.inr j))
  let F (q : (I → S) × (I → S)) := f q.1*f q.2
  let G (q : (J → S) × (J → S)) := g q.1*g q.2
  change _ = ∑ p, ∑ r, (U p * ‖swapAverage F p‖^2) * (V r * ‖swapAverage G r‖^2)
  rw [← Fintype.sum_prod_type
    (fun pr : (((I → S) × (I → S)) × ((J → S) × (J → S))) =>
      (U pr.1 * ‖swapAverage F pr.1‖ ^ 2) * (V pr.2 * ‖swapAverage G pr.2‖ ^ 2))]
  apply Fintype.sum_equiv (sumWordPairs I J S)
  intro p
  simp_rw [swapAverage_tensor_word]
  change coordinatePairMass w p * ‖swapAverage F (sumWordPairs I J S p).1 *
    swapAverage G (sumWordPairs I J S p).2‖^2 = _
  rw [sumWordPairs_product_weight, norm_mul, mul_pow]
  dsimp only [U,V]
  ring

end Green17
