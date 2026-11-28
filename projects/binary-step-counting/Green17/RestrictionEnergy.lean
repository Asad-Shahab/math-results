module
public import Green17.NearSwapNormalize

/-! The three finite moment identities used in the restriction potential. -/
public section
open scoped BigOperators
namespace Green17

theorem wordL2Energy_nonneg {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i a, 0 ≤ w i a) :
    0 ≤ wordL2Energy w f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun i _ => hw i _) (sq_nonneg _)

theorem wordProductMass_total {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (h : ∀ i, ∑ a, w i a = 1) :
    (∑ x : I → S, ∏ i, w i (x i)) = 1 := by
  rw [← Fintype.prod_sum (fun i a => w i a)]
  simp [h]

theorem wordL2Energy_bound {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i a, 0 ≤ w i a) (h1 : ∀ i, ∑ a, w i a = 1)
    (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) :
    wordL2Energy w f ≤ B^2 := by
  unfold wordL2Energy
  calc
    _ ≤ ∑ x : I → S, (∏ i, w i (x i)) * B^2 :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hB x) 2) (Finset.prod_nonneg fun i _ => hw i _)
    _ = _ := by rw [← Finset.sum_mul, wordProductMass_total w h1, one_mul]

theorem sqrt_wordSwapEnergy_le_L2 {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i a, 0 ≤ w i a) :
    √(wordSwapEnergy w f f) ≤ wordL2Energy w f := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨wordL2Energy_nonneg w f hw,?_⟩
  rw [pow_two]
  exact wordSwapEnergy_le_norm_products w f f hw

theorem wordL2Energy_restriction_mean {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ) :
    (∑ x : I → S, (∏ i, w (Sum.inl i) (x i)) *
      wordL2Energy (fun j => w (Sum.inr j)) (restrictSumLeft f x)) = wordL2Energy w f := by
  rw [wordL2Energy_split]
  simp only [wordL2Energy, restrictSumLeft, Finset.mul_sum, mul_assoc]

theorem wordL2Energy_productTest {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (p : I → S → ℂ) (hp : unitCoordinateFactors w p) :
    wordL2Energy w (wordProductTest p) = 1 := by
  unfold wordL2Energy
  simp only [wordProductTest, norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact wordProductMass_total (fun i a => w i a * ‖p i a‖^2) hp

end Green17
