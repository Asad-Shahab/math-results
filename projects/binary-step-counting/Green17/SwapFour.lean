module
public import Green17.MaskRectangle

/-! Four-function swap Cauchy–Schwarz for independent coordinate laws. -/
public section
open scoped BigOperators
namespace Green17

/-- The four-function swap average, with the last two functions conjugated. -/
@[expose] noncomputable def wordSwapFour {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f₁ f₂ f₃ f₄ : (I → S) → ℂ) : ℂ :=
  ∑ p : (I → S) × (I → S), (((∏ i, w i (p.1 i)) * (∏ i, w i (p.2 i)) : ℝ) : ℂ) *
    (f₁ p.1 * f₂ p.2 * star (swapAverage (fun q => f₃ q.1 * f₄ q.2) p))

theorem wordSwapEnergy_nonneg {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f g : (I → S) → ℂ) (hw : ∀ i a, 0 ≤ w i a) :
    0 ≤ wordSwapEnergy w f g := by
  unfold wordSwapEnergy
  exact div_nonneg (Finset.sum_nonneg fun m _ => maskEnergy_nonneg m w f g hw) (Nat.cast_nonneg _)

theorem wordSwapFour_repeated {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f g : (I → S) → ℂ) :
    wordSwapFour w f g f g = (wordSwapEnergy w f g : ℂ) :=
  swapRank_gram_eq_energy w f g

/-- BKLM VI Lemma 3.5(2) with the product-law weights and rank-one pair tests exposed. -/
theorem wordSwapFour_sq_le {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f₁ f₂ f₃ f₄ : (I → S) → ℂ) (hw : ∀ i a, 0 ≤ w i a) :
    ‖wordSwapFour w f₁ f₂ f₃ f₄‖ ^ 2 ≤
      wordSwapEnergy w f₁ f₂ * wordSwapEnergy w f₃ f₄ := by
  let W (p : (I → S) × (I → S)) := (∏ i, w i (p.1 i)) * (∏ i, w i (p.2 i))
  have hi (s : Finset I) (p : (I → S) × (I → S)) : W (exchangePair s p) = W p := by
    simp only [W, ← Finset.prod_mul_distrib]
    exact prod_pair_weight_exchange_invariant w s p
  have hn (p : (I → S) × (I → S)) : 0 ≤ W p :=
    mul_nonneg (Finset.prod_nonneg fun i _ => hw i (p.1 i))
      (Finset.prod_nonneg fun i _ => hw i (p.2 i))
  rw [wordSwapEnergy_eq_gram_sq, wordSwapEnergy_eq_gram_sq]
  exact swap_inner_cauchy_schwarz W (fun p => f₁ p.1 * f₂ p.2) (fun p => f₃ p.1 * f₄ p.2) hi hn

/-- Full fourth-power swap inequality on four possibly distinct tests. -/
theorem wordSwapFour_fourth_le {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f₁ f₂ f₃ f₄ : (I → S) → ℂ) (hw : ∀ i a, 0 ≤ w i a) :
    ‖wordSwapFour w f₁ f₂ f₃ f₄‖ ^ 4 ≤
      wordSwapEnergy w f₁ f₁ * wordSwapEnergy w f₂ f₂ *
        (wordSwapEnergy w f₃ f₃ * wordSwapEnergy w f₄ f₄) := by
  calc
    _ = (‖wordSwapFour w f₁ f₂ f₃ f₄‖ ^ 2) ^ 2 := by ring
    _ ≤ (wordSwapEnergy w f₁ f₂ * wordSwapEnergy w f₃ f₄) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (wordSwapFour_sq_le w f₁ f₂ f₃ f₄ hw) 2
    _ = wordSwapEnergy w f₁ f₂ ^ 2 * wordSwapEnergy w f₃ f₄ ^ 2 := by rw [mul_pow]
    _ ≤ _ := mul_le_mul (wordSwapEnergy_mixed_sq_le w f₁ f₂ hw)
      (wordSwapEnergy_mixed_sq_le w f₃ f₄ hw) (sq_nonneg _)
      (mul_nonneg (wordSwapEnergy_nonneg w f₁ f₁ hw) (wordSwapEnergy_nonneg w f₂ f₂ hw))

end Green17
