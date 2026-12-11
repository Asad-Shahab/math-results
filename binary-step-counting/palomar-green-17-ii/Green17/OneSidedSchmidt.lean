module
public import Green17.SchmidtSwapKernel

/-! Ignoring one block of masks can only increase the swap energy. -/
public section
open scoped BigOperators
namespace Green17

theorem schmidt_pair_projector_both {I J S K : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J]
    (f : (I ⊕ J → S) → ℂ) (a : K → (I → S) → ℂ) (b : K → (J → S) → ℂ) (lam : K → ℝ)
    (hf : ∀ z, f z =
      ∑ k, (lam k : ℂ) * a k (fun i => z (Sum.inl i)) * b k (fun j => z (Sum.inr j)))
    (p : ((I ⊕ J) → S) × ((I ⊕ J) → S)) :
    swapAverage (fun q => f q.1 * f q.2) p =
      swapAverage (fun q => ∑ k : K × K, schmidtPairCoeff b lam (sumWordPairs I J S p).2 k *
        (a k.1 q.1 * a k.2 q.2)) (sumWordPairs I J S p).1 := by
  let G (q : (I → S) × (I → S)) (r : (J → S) × (J → S)) :=
    (∑ k, (lam k : ℂ) * a k q.1 * b k r.1) * ∑ k, (lam k : ℂ) * a k q.2 * b k r.2
  have hfun : (fun q : ((I ⊕ J) → S) × ((I ⊕ J) → S) => f q.1 * f q.2) =
      fun q => G (sumWordPairs I J S q).1 (sumWordPairs I J S q).2 := by
    funext q
    rw [hf q.1,hf q.2]
    rfl
  rw [hfun, swapAverage_sum_coordinates]
  have hright (q : (I → S) × (I → S)) (r : (J → S) × (J → S)) :
      swapAverage (G q) r =
          ∑ k : K × K, schmidtPairCoeff b lam r k * (a k.1 q.1 * a k.2 q.2) := by
    have he : G q = fun r =>
        ∑ k : K × K, ((lam k.1 : ℂ) * (lam k.2 : ℂ) * (a k.1 q.1 * a k.2 q.2)) *
          (b k.1 r.1 * b k.2 r.2) := by
      funext r
      dsimp only [G]
      rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he, swapAverage_sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    unfold schmidtPairCoeff
    ring
  simp_rw [hright]


theorem wordSwapEnergy_le_one_sided_schmidt {I J S K : Type*} [Fintype I] [Fintype J] [Fintype S] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ)
    (a : K → (I → S) → ℂ) (b : K → (J → S) → ℂ) (lam : K → ℝ)
    (hw : ∀ i x, 0 ≤ w i x)
    (ha : ∀ i j, finiteWeightedInner (fun x : I → S => ∏ k, w (Sum.inl k) (x k)) (a i) (a j) =
      if i = j then 1 else 0)
    (hf : ∀ z, f z =
      ∑ k, (lam k : ℂ) * a k (fun i => z (Sum.inl i)) * b k (fun j => z (Sum.inr j))) :
    wordSwapEnergy w f f ≤
      ∑ i : K, ∑ j : K, lam i ^ 2 * lam j ^ 2 *
        wordSwapEnergy (fun k => w (Sum.inr k)) (b i) (b j) := by
  let W := coordinatePairMass (fun i : I => w (Sum.inl i))
  let V := coordinatePairMass (fun j : J => w (Sum.inr j))
  let C := schmidtPairCoeff b lam
  let A (k : K × K) (q : (I → S) × (I → S)) := a k.1 q.1 * a k.2 q.2
  have hA : ∀ i j, finiteWeightedInner W (A i) (A j) = if i = j then 1 else 0 :=
    weighted_orthonormal_pair (fun x : I → S => ∏ k, w (Sum.inl k) (x k)) a ha
  rw [wordSwapEnergy_eq_gram_sq]
  simp_rw [schmidt_pair_projector_both f a b lam hf]
  calc
    _ = ∑ r, V r * ∑ q, W q * ‖swapAverage (fun t => ∑ k : K × K, C r k * A k t) q‖^2 := by
      let H (p : (((I → S) × (I → S)) × ((J → S) × (J → S)))) :=
        W p.1 * V p.2 * ‖swapAverage (fun t => ∑ k : K × K, C p.2 k * A k t) p.1‖^2
      calc
        _ = ∑ p, H p := by
          apply Fintype.sum_equiv (sumWordPairs I J S)
          intro p
          change coordinatePairMass w p * _ = _
          rw [sumWordPairs_product_weight]
        _ = _ := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q _
          dsimp only [H]
          ring
    _ ≤ ∑ r, V r * ∑ k : K × K, ‖C r k‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro r _
      have hv : 0 ≤ V r := mul_nonneg
        (Finset.prod_nonneg fun j _ => hw (Sum.inr j) _)
        (Finset.prod_nonneg fun j _ => hw (Sum.inr j) _)
      apply mul_le_mul_of_nonneg_left _ hv
      have H := swapAverage_contracts_sq W (fun t => ∑ k : K × K, C r k * A k t)
        (coordinatePairMass_exchange _)
        (fun q => mul_nonneg (Finset.prod_nonneg fun i _ => hw (Sum.inl i) _)
          (Finset.prod_nonneg fun i _ => hw (Sum.inl i) _))
      exact H.trans_eq (weighted_orthonormal_sum_norm_sq W A (C r) hA)
    _ = ∑ k : K × K, (lam k.1 ^ 2 * lam k.2 ^ 2) *
          ∑ r, V r * ‖swapAverage (fun q => b k.1 q.1 * b k.2 q.2) r‖ ^ 2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro r _
      simp only [C, schmidtPairCoeff, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [wordSwapEnergy_eq_gram_sq]
      rfl

end Green17
