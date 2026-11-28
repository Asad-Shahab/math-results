module
public import Green17.NearSwapStep
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Fourth-root triangle inequality for the finite swap energy. -/
public section
open scoped BigOperators
namespace Green17

@[expose] noncomputable def wordSwapFourthNorm {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (w : I → S → ℝ) (f : (I → S) → ℂ) : ℝ :=
  √(√(wordSwapEnergy w f f))

variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
variable (w : I → S → ℝ) (f g f₁ f₂ f₃ f₄ : (I → S) → ℂ)

theorem wordSwapFourthNorm_nonneg : 0 ≤ wordSwapFourthNorm w f := Real.sqrt_nonneg _

theorem wordSwapFourthNorm_pow_four (hw : ∀ i a, 0 ≤ w i a) :
    wordSwapFourthNorm w f ^ 4 = wordSwapEnergy w f f := by
  calc
    _ = ((wordSwapFourthNorm w f)^2)^2 := by ring
    _ = (√(wordSwapEnergy w f f))^2 := by
      rw [wordSwapFourthNorm, Real.sq_sqrt (Real.sqrt_nonneg _)]
    _ = _ := Real.sq_sqrt (wordSwapEnergy_nonneg w f f hw)

theorem wordSwapFour_le_fourthNorm (hw : ∀ i a, 0 ≤ w i a) :
    ‖wordSwapFour w f₁ f₂ f₃ f₄‖ ≤
      wordSwapFourthNorm w f₁ * wordSwapFourthNorm w f₂ *
      (wordSwapFourthNorm w f₃ * wordSwapFourthNorm w f₄) := by
  apply le_of_pow_le_pow_left₀ (by positivity : (4 : ℕ) ≠ 0) (mul_nonneg (mul_nonneg (wordSwapFourthNorm_nonneg w f₁) (wordSwapFourthNorm_nonneg w f₂))
    (mul_nonneg (wordSwapFourthNorm_nonneg w f₃) (wordSwapFourthNorm_nonneg w f₄)))
  simp only [mul_pow, wordSwapFourthNorm_pow_four _ _ hw]
  exact wordSwapFour_fourth_le _ _ _ _ _ hw

theorem wordSwapFour_add_first :
    wordSwapFour w (f + g) f₂ f₃ f₄ =
      wordSwapFour w f f₂ f₃ f₄ + wordSwapFour w g f₂ f₃ f₄ := by
  simp only [wordSwapFour, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]

theorem wordSwapFour_add_second :
    wordSwapFour w f₁ (f + g) f₃ f₄ =
      wordSwapFour w f₁ f f₃ f₄ + wordSwapFour w f₁ g f₃ f₄ := by
  simp only [wordSwapFour, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]

theorem wordSwapFour_add_third :
    wordSwapFour w f₁ f₂ (f + g) f₄ =
      wordSwapFour w f₁ f₂ f f₄ + wordSwapFour w f₁ f₂ g f₄ := by
  simp only [wordSwapFour, swapAverage, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib,
    add_div, star_add]

theorem wordSwapFour_add_fourth :
    wordSwapFour w f₁ f₂ f₃ (f + g) =
      wordSwapFour w f₁ f₂ f₃ f + wordSwapFour w f₁ f₂ f₃ g := by
  simp only [wordSwapFour, swapAverage, Pi.add_apply, mul_add, Finset.sum_add_distrib,
    add_div, star_add]

/-- Triangle inequality for the swap fourth-root seminorm. -/
theorem wordSwapFourthNorm_add (hw : ∀ i a, 0 ≤ w i a) :
    wordSwapFourthNorm w (f + g) ≤ wordSwapFourthNorm w f + wordSwapFourthNorm w g := by
  let N := wordSwapFourthNorm w f + wordSwapFourthNorm w g
  have h₁ (a b c : (I → S) → ℂ) :
      ‖wordSwapFour w (f + g) a b c‖ ≤
        N * wordSwapFourthNorm w a * (wordSwapFourthNorm w b * wordSwapFourthNorm w c) := by
    rw [wordSwapFour_add_first]
    refine (norm_add_le _ _).trans ?_
    dsimp [N]
    rw [add_mul, add_mul]
    exact add_le_add (wordSwapFour_le_fourthNorm _ _ _ _ _ hw)
      (wordSwapFour_le_fourthNorm _ _ _ _ _ hw)
  have h₂ (b c : (I → S) → ℂ) :
      ‖wordSwapFour w (f + g) (f + g) b c‖ ≤
        N * N * (wordSwapFourthNorm w b * wordSwapFourthNorm w c) := by
    rw [wordSwapFour_add_second]
    refine (norm_add_le _ _).trans ?_
    exact (add_le_add (h₁ f b c) (h₁ g b c)).trans_eq (by dsimp [N]; ring)
  have h₃ (c : (I → S) → ℂ) :
      ‖wordSwapFour w (f + g) (f + g) (f + g) c‖ ≤ N * N * (N * wordSwapFourthNorm w c) := by
    rw [wordSwapFour_add_third]
    refine (norm_add_le _ _).trans ?_
    exact (add_le_add (h₂ f c) (h₂ g c)).trans_eq (by dsimp [N]; ring)
  have h₄ :
      ‖wordSwapFour w (f + g) (f + g) (f + g) (f + g)‖ ≤ N * N * (N * N) := by
    rw [wordSwapFour_add_fourth]
    refine (norm_add_le _ _).trans ?_
    exact (add_le_add (h₃ f) (h₃ g)).trans_eq (by dsimp [N]; ring)
  rw [wordSwapFour_repeated, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (wordSwapEnergy_nonneg _ _ _ hw)] at h₄
  apply le_of_pow_le_pow_left₀ (by positivity : (4 : ℕ) ≠ 0) (add_nonneg (wordSwapFourthNorm_nonneg w f) (wordSwapFourthNorm_nonneg w g))
  rw [wordSwapFourthNorm_pow_four _ _ hw]
  exact h₄.trans_eq (by change N * N * (N * N) = N^4; ring)

theorem wordSwapFourthNorm_zero : wordSwapFourthNorm w (0 : (I → S) → ℂ) = 0 := by
  suffices wordSwapEnergy w (0 : (I → S) → ℂ) 0 = 0 by simp [wordSwapFourthNorm,this]
  rw [← Complex.ofReal_inj, ← wordSwapFour_repeated]
  simp [wordSwapFour]

theorem wordSwapFourthNorm_sum_le {J : Type*} (s : Finset J) (F : J → (I → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) :
    wordSwapFourthNorm w (∑ j ∈ s, F j) ≤ ∑ j ∈ s, wordSwapFourthNorm w (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wordSwapFourthNorm_zero]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (wordSwapFourthNorm_add w (F j) (∑ k ∈ s, F k) hw).trans
      (add_le_add (le_refl (wordSwapFourthNorm w (F j))) ih)

/-- The swap seminorm is dominated by the product-law L² norm. -/
theorem wordSwapFourthNorm_le_L2 (hw : ∀ i a, 0 ≤ w i a) :
    wordSwapFourthNorm w f ≤ √(wordL2Energy w f) := by
  have he : 0 ≤ wordL2Energy w f := by
    unfold wordL2Energy
    exact Finset.sum_nonneg fun x _ => mul_nonneg (Finset.prod_nonneg fun i _ => hw i (x i)) (sq_nonneg _)
  have h := wordSwapEnergy_le_norm_products w f f hw
  change wordSwapEnergy w f f ≤ wordL2Energy w f * wordL2Energy w f at h
  apply le_of_pow_le_pow_left₀ (by positivity : (4 : ℕ) ≠ 0) (Real.sqrt_nonneg (wordL2Energy w f))
  rw [wordSwapFourthNorm_pow_four _ _ hw]
  convert h using 1
  calc
    (√(wordL2Energy w f))^4 = ((√(wordL2Energy w f))^2)^2 := by ring
    _ = wordL2Energy w f * wordL2Energy w f := by rw [Real.sq_sqrt he, pow_two]

/-- Scaling a test by a complex scalar multiplies the diagonal energy
by the scalar's fourth power in absolute value. -/
theorem wordSwapEnergy_smul_same (c : ℂ) :
    wordSwapEnergy w (c • f) (c • f) = ‖c‖^4 * wordSwapEnergy w f f := by
  rw [wordSwapEnergy_eq_gram_sq, wordSwapEnergy_eq_gram_sq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have h (q : (I → S) × (I → S)) :
      (c • f) q.1 * (c • f) q.2 = c^2 * (f q.1 * f q.2) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hs :
      swapAverage (fun q => (c • f) q.1 * (c • f) q.2) p =
        c^2 * swapAverage (fun q => f q.1 * f q.2) p := by
    simp_rw [h]
    unfold swapAverage
    rw [← Finset.mul_sum, mul_div_assoc]
  rw [hs, norm_mul, Complex.norm_pow]
  ring

/-- Absolute homogeneity, including complex scalars. -/
theorem wordSwapFourthNorm_smul (c : ℂ) (hw : ∀ i a, 0 ≤ w i a) :
    wordSwapFourthNorm w (c • f) = ‖c‖ * wordSwapFourthNorm w f := by
  have h : wordSwapFourthNorm w (c • f)^4 = (‖c‖ * wordSwapFourthNorm w f)^4 := by
    rw [mul_pow, wordSwapFourthNorm_pow_four _ _ hw, wordSwapFourthNorm_pow_four _ _ hw,
      wordSwapEnergy_smul_same]
  apply le_antisymm
  · exact le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0)
      (mul_nonneg (norm_nonneg _) (wordSwapFourthNorm_nonneg _ _)) h.le
  · exact le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0)
      (wordSwapFourthNorm_nonneg _ _) h.ge

end Green17
