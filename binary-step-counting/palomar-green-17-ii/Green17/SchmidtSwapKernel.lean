module
public import Green17.SwapAverageFactor

/-! The projected swap pair of a Schmidt expansion at one coordinate. -/
public section
open scoped BigOperators
namespace Green17

/-- Component used when applying the swap projector to a tensor of a
Schmidt expansion with itself. -/
@[expose] noncomputable def schmidtPairCoeff {J S K : Type*} [Fintype J] [DecidableEq J]
    (b : K → (J → S) → ℂ) (lam : K → ℝ) (r : (J → S) × (J → S)) (k : K × K) : ℂ :=
  ((lam k.1 : ℂ) * (lam k.2 : ℂ)) * swapAverage (fun t => b k.1 t.1 * b k.2 t.2) r

theorem schmidtPairCoeff_symm {J S K : Type*} [Fintype J] [DecidableEq J]
    (b : K → (J → S) → ℂ) (lam : K → ℝ) (r : (J → S) × (J → S)) (k : K × K) :
    schmidtPairCoeff b lam r k.swap = schmidtPairCoeff b lam r k := by
  simp only [schmidtPairCoeff, Prod.fst_swap, Prod.snd_swap]
  rw [swapAverage_rank_flip (b k.1) (b k.2), mul_comm (lam k.2 : ℂ)]

/-- Expand the swap projector pointwise, splitting off one coordinate. -/
theorem schmidt_pair_projector {I J S K : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [Subsingleton I]
    (f : (I ⊕ J → S) → ℂ) (a : K → (I → S) → ℂ) (b : K → (J → S) → ℂ) (lam : K → ℝ)
    (hf : ∀ z, f z =
      ∑ k, (lam k : ℂ) * a k (fun i => z (Sum.inl i)) * b k (fun j => z (Sum.inr j)))
    (p : ((I ⊕ J) → S) × ((I ⊕ J) → S)) :
    swapAverage (fun q => f q.1 * f q.2) p =
      ∑ k : K × K, schmidtPairCoeff b lam (sumWordPairs I J S p).2 k *
        (a k.1 (sumWordPairs I J S p).1.1 * a k.2 (sumWordPairs I J S p).1.2) := by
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
  apply singleton_spectral_average
  exact schmidtPairCoeff_symm b lam _


/-- Exact quadratic spectral expansion of the swap energy at a singleton
coordinate, with squared Schmidt coefficients as weights. -/
theorem wordSwapEnergy_schmidt {I J S K : Type*} [Fintype I] [Fintype J] [Fintype S] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [Subsingleton I]
    (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ)
    (a : K → (I → S) → ℂ) (b : K → (J → S) → ℂ) (lam : K → ℝ)
    (ha : ∀ i j, finiteWeightedInner (fun x : I → S => ∏ k, w (Sum.inl k) (x k)) (a i) (a j) =
      if i = j then 1 else 0)
    (hf : ∀ z, f z =
      ∑ k, (lam k : ℂ) * a k (fun i => z (Sum.inl i)) * b k (fun j => z (Sum.inr j))) :
    wordSwapEnergy w f f =
      ∑ i : K, ∑ j : K, lam i ^ 2 * lam j ^ 2 *
        wordSwapEnergy (fun k => w (Sum.inr k)) (b i) (b j) := by
  let W := coordinatePairMass (fun i : I => w (Sum.inl i))
  let V := coordinatePairMass (fun j : J => w (Sum.inr j))
  let C := schmidtPairCoeff b lam
  let A (k : K × K) (q : (I → S) × (I → S)) := a k.1 q.1 * a k.2 q.2
  have hA : ∀ i j, finiteWeightedInner W (A i) (A j) = if i = j then 1 else 0 :=
    weighted_orthonormal_pair (fun x : I → S => ∏ k, w (Sum.inl k) (x k)) a ha
  rw [wordSwapEnergy_eq_gram_sq]
  simp_rw [schmidt_pair_projector f a b lam hf]
  calc
    _ = ∑ p : (((I → S) × (I → S)) × ((J → S) × (J → S))),
          W p.1 * V p.2 * ‖∑ k : K × K, C p.2 k * A k p.1‖ ^ 2 := by
      apply Fintype.sum_equiv (sumWordPairs I J S)
      intro p
      change coordinatePairMass w p * ‖∑ k, C (sumWordPairs I J S p).2 k *
        A k (sumWordPairs I J S p).1‖ ^ 2 = _
      rw [sumWordPairs_product_weight]
    _ = ∑ r, V r * ∑ k : K × K, ‖C r k‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [← weighted_orthonormal_sum_norm_sq W A (C r) hA, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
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
