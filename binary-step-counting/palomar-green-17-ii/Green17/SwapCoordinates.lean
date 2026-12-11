module
public import Green17.SwapJoint
public import Mathlib.Data.Finset.Sum

/-! Splitting the finite swap experiment into independent coordinate blocks. -/
public section
open scoped BigOperators
namespace Green17

/-- Split each of two words into its left and right coordinate blocks. -/
@[expose] def sumWordPairs (I J S : Type*) :
    (((I ⊕ J) → S) × ((I ⊕ J) → S)) ≃
      (((I → S) × (I → S)) × ((J → S) × (J → S))) :=
  ((Equiv.sumArrowEquivProdArrow I J S).prodCongr
    (Equiv.sumArrowEquivProdArrow I J S)).trans (rectPairEquiv _ _)

theorem sumWordPairs_exchange {I J S : Type*} [DecidableEq I] [DecidableEq J]
    (m : Finset (I ⊕ J)) (p : ((I ⊕ J) → S) × ((I ⊕ J) → S)) :
    sumWordPairs I J S (exchangePair m p) =
      (exchangePair m.toLeft (sumWordPairs I J S p).1,
       exchangePair m.toRight (sumWordPairs I J S p).2) := by
  apply Prod.ext <;> apply Prod.ext <;> funext i <;>
    simp [sumWordPairs, rectPairEquiv, exchangePair, exchange]

theorem sumWordPairs_product_weight {I J S : Type*} [Fintype I] [Fintype J]
    (w : I ⊕ J → S → ℝ) (p : ((I ⊕ J) → S) × ((I ⊕ J) → S)) :
    coordinatePairMass w p =
      coordinatePairMass (fun i => w (Sum.inl i)) (sumWordPairs I J S p).1 *
      coordinatePairMass (fun j => w (Sum.inr j)) (sumWordPairs I J S p).2 := by
  simp only [coordinatePairMass, Fintype.prod_sum_type, sumWordPairs,
    Equiv.trans_apply, Equiv.prodCongr_apply, rectPairEquiv, Equiv.coe_fn_mk,
    Prod.map_fst, Prod.map_snd, Equiv.sumArrowEquivProdArrow_apply_fst,
    Equiv.sumArrowEquivProdArrow_apply_snd]
  ring

theorem card_sum_masks {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] :
    Fintype.card (Finset (I ⊕ J)) = Fintype.card (Finset I) * Fintype.card (Finset J) := by
  rw [Fintype.card_congr (Finset.sumEquiv (α := I) (β := J)).toEquiv, Fintype.card_prod]


/-- Factor a weighted swap on a union into two independent swap experiments. -/
theorem swapJointMean_sum_coordinates {I J S : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype S]
    (w : I ⊕ J → S → ℝ)
    (H : ((I → S) × (I → S)) → ((I → S) × (I → S)) →
        ((J → S) × (J → S)) → ((J → S) × (J → S)) → ℂ) :
    swapJointMean (fun p => (coordinatePairMass w p : ℂ))
      (fun p q => H (sumWordPairs I J S p).1 (sumWordPairs I J S q).1
        (sumWordPairs I J S p).2 (sumWordPairs I J S q).2) =
      swapJointMean (fun p => (coordinatePairMass (fun i => w (Sum.inl i)) p : ℂ))
        (fun p q => swapJointMean (fun r => (coordinatePairMass (fun j => w (Sum.inr j)) r : ℂ))
          (fun r s => H p q r s)) := by
  classical
  let W (p : (I → S) × (I → S)) : ℂ := coordinatePairMass (fun i => w (Sum.inl i)) p
  let V (r : (J → S) × (J → S)) : ℂ := coordinatePairMass (fun j => w (Sum.inr j)) r
  let K (m : Finset I) (p : (I → S) × (I → S)) (n : Finset J) (r : (J → S) × (J → S)) :=
    W p * V r * H p (exchangePair m p) r (exchangePair n r)
  let a : ℂ := Fintype.card (Finset I)
  let b : ℂ := Fintype.card (Finset J)
  calc
    _ = (∑ m, ∑ n, ∑ p, ∑ r, K m p n r) / (a * b) := by
      unfold swapJointMean
      rw [card_sum_masks, Nat.cast_mul]
      congr 1
      rw [← Fintype.sum_prod_type (fun mn : Finset I × Finset J => ∑ p, ∑ r, K mn.1 p mn.2 r)]
      apply Fintype.sum_equiv Finset.sumEquiv.toEquiv
      intro m
      change _ = ∑ p, ∑ r, K m.toLeft p m.toRight r
      rw [← Fintype.sum_prod_type (fun pr : ((I → S) × (I → S)) × ((J → S) × (J → S)) =>
        K m.toLeft pr.1 m.toRight pr.2)]
      apply Fintype.sum_equiv (sumWordPairs I J S)
      intro p
      dsimp only
      rw [sumWordPairs_exchange, sumWordPairs_product_weight, Complex.ofReal_mul]
    _ = (∑ m, ∑ p, ∑ n, ∑ r, K m p n r) / (a * b) := by
      congr 1
      exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = _ := by
      unfold swapJointMean
      change _ = (∑ m : Finset I, ∑ p, W p *
        ((∑ n : Finset J, ∑ r, V r * H p (exchangePair m p) r (exchangePair n r)) / b)) / a
      rw [mul_comm a b, ← div_div]
      congr 1
      simp only [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro p _
      simp only [Finset.mul_sum, K, mul_assoc]


theorem wordSwapFour_eq_swapJointMean {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f₁ f₂ f₃ f₄ : (I → S) → ℂ) :
    wordSwapFour w f₁ f₂ f₃ f₄ = swapJointMean
      (fun p => (coordinatePairMass w p : ℂ))
      (fun p q => f₁ p.1 * f₂ p.2 * star (f₃ q.1 * f₄ q.2)) := by
  unfold wordSwapFour swapJointMean
  rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  simp only [swapAverage, star_div₀, star_natCast, star_sum, coordinatePairMass,
    ← Finset.mul_sum]
  ring

/-- Restrict a function on a disjoint union to one fixed left word. -/
@[expose] def restrictSumLeft {I J S : Type*} (f : (I ⊕ J → S) → ℂ)
    (z : I → S) (x : J → S) : ℂ :=
  f (Sum.elim z x)

theorem wordSwapFour_sum_restrictions {I J S : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype S]
    (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ) :
    wordSwapFour w f f f f =
      swapJointMean (fun p => (coordinatePairMass (fun i => w (Sum.inl i)) p : ℂ)) (fun p q =>
        wordSwapFour (fun j => w (Sum.inr j)) (restrictSumLeft f p.1) (restrictSumLeft f p.2)
          (restrictSumLeft f q.1) (restrictSumLeft f q.2)) := by
  let H (p q : (I → S) × (I → S)) (r s : (J → S) × (J → S)) :=
    restrictSumLeft f p.1 r.1 * restrictSumLeft f p.2 r.2 *
      star (restrictSumLeft f q.1 s.1 * restrictSumLeft f q.2 s.2)
  rw [wordSwapFour_eq_swapJointMean]
  simp_rw [wordSwapFour_eq_swapJointMean]
  convert swapJointMean_sum_coordinates w H using 1
  congr 1
  funext p q
  have ht (x : I ⊕ J → S) :
      Sum.elim ((Equiv.sumArrowEquivProdArrow I J S x).1)
        ((Equiv.sumArrowEquivProdArrow I J S x).2) = x := by
    funext i; cases i <;> rfl
  simp only [H, sumWordPairs, Equiv.trans_apply, Equiv.prodCongr_apply, rectPairEquiv,
    Equiv.coe_fn_mk, Prod.map_fst, Prod.map_snd, restrictSumLeft, ht]


/-- Restricting either coordinate block does not decrease the mean square root
of the swap energy (BKLM VI Lemma 3.7, with arbitrary product-law weights). -/
theorem wordSwapEnergy_sum_restriction_mono {I J S : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype S]
    (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ)
    (hw : ∀ i x, 0 ≤ w i x) :
    √(wordSwapEnergy w f f) ≤ ∑ y : I → S, (∏ i, w (Sum.inl i) (y i)) *
      √(wordSwapEnergy (fun j => w (Sum.inr j)) (restrictSumLeft f y) (restrictSumLeft f y)) := by
  let v (y : I → S) := ∏ i, w (Sum.inl i) (y i)
  let W := coordinatePairMass (fun (i : I) => w (Sum.inl i))
  let μ := swapJointWeight W
  have hμ : ∀ p, 0 ≤ μ p := swapJointWeight_nonneg W
    (fun p => mul_nonneg (Finset.prod_nonneg fun i _ => hw _ _)
      (Finset.prod_nonneg fun i _ => hw _ _))
  have h₁ (H : (I → S) × (I → S) → ℝ) :
      (∑ p, μ p * H p.1) = ∑ p : (I → S) × (I → S), v p.1 * v p.2 * H p := by
    change (∑ p, swapJointWeight W p * (fun a _ => H a) p.1 p.2) = _
    rw [← swapJointMean_eq_mass_sum W (fun a _ => H a), swapJointMean_first]
    rfl
  have h₂ (H : (I → S) × (I → S) → ℝ) :
      (∑ p, μ p * H p.2) = ∑ p : (I → S) × (I → S), v p.1 * v p.2 * H p := by
    change (∑ p, swapJointWeight W p * (fun _ b => H b) p.1 p.2) = _
    rw [← swapJointMean_eq_mass_sum W (fun _ b => H b)]
    exact swapJointMean_second _ H
  have h := wordSwapFour_restriction_sum_le (fun (j : J) => w (Sum.inr j)) μ v
    (restrictSumLeft f) (fun j x => hw _ _) hμ h₁ h₂
  let C (a b : (I → S) × (I → S)) :=
    wordSwapFour (fun (j : J) => w (Sum.inr j)) (restrictSumLeft f a.1)
      (restrictSumLeft f a.2) (restrictSumLeft f b.1) (restrictSumLeft f b.2)
  change ‖∑ p, ((swapJointWeight (A := ℝ) W p : ℝ) : ℂ) * C p.1 p.2‖ ≤ _ at h
  simp_rw [← swapJointWeight_complex] at h
  rw [← swapJointMean_eq_mass_sum (fun p => (W p : ℂ)) C] at h
  change ‖swapJointMean _ (fun p q => C p q)‖ ≤ _ at h
  rw [← wordSwapFour_sum_restrictions, wordSwapFour_repeated,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wordSwapEnergy_nonneg w f f hw)] at h
  apply Real.sqrt_le_iff.mpr
  exact ⟨Finset.sum_nonneg (fun y _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => hw _ _) (Real.sqrt_nonneg _)), h⟩

end Green17
