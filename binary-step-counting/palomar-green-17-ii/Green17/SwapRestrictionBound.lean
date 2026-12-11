module
public import Green17.SwapFour

/-! Jensen step for the restriction monotonicity of the swap energy. -/
public section
open scoped BigOperators
namespace Green17

/-- Bound the swap over mixtures of four restricted sections, provided both
pairs of restriction labels have the same independent marginals. -/
theorem wordSwapFour_restriction_sum_le {I S Y : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [Fintype Y] (w : I → S → ℝ) (μ : ((Y × Y) × (Y × Y)) → ℝ)
    (v : Y → ℝ) (f : Y → (I → S) → ℂ) (hw : ∀ i x, 0 ≤ w i x)
    (hμ : ∀ p, 0 ≤ μ p)
    (h₁ : ∀ H : Y × Y → ℝ, (∑ p, μ p * H p.1) =
      ∑ p : Y × Y, v p.1 * v p.2 * H p)
    (h₂ : ∀ H : Y × Y → ℝ, (∑ p, μ p * H p.2) =
      ∑ p : Y × Y, v p.1 * v p.2 * H p) :
    ‖∑ p, (μ p : ℂ) * wordSwapFour w (f p.1.1) (f p.1.2) (f p.2.1) (f p.2.2)‖ ≤
      (∑ y, v y * √(wordSwapEnergy w (f y) (f y))) ^ 2 := by
  let E (y : Y) := wordSwapEnergy w (f y) (f y)
  let R (p : Y × Y) := √(E p.1) * √(E p.2)
  let A (p : (Y × Y) × (Y × Y)) :=
    ‖wordSwapFour w (f p.1.1) (f p.1.2) (f p.2.1) (f p.2.2)‖
  have hr (p : Y × Y) : 0 ≤ R p := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hra (p : (Y × Y) × (Y × Y)) : A p ^ 2 ≤ R p.1 * R p.2 := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (hr p.1) (hr p.2))
    change (A p ^ 2) ^ 2 ≤ (R p.1 * R p.2) ^ 2
    calc
      _ = A p ^ 4 := by ring
      _ ≤ E p.1.1 * E p.1.2 * (E p.2.1 * E p.2.2) :=
        wordSwapFour_fourth_le w _ _ _ _ hw
      _ = _ := by
        have hsq (y : Y) : √(E y) ^ 2 = E y := Real.sq_sqrt (wordSwapEnergy_nonneg w _ _ hw)
        simp only [R, mul_pow, hsq]
  have hcs := sum_sq_le_sum_mul_sum_of_pointwise Finset.univ μ A
    (fun p => R p.1) (fun p => R p.2) (fun p _ => hμ p) (fun p _ => norm_nonneg _)
    (fun p _ => hr p.1) (fun p _ => hr p.2) (fun p _ => hra p)
  have hprod : (∑ p : Y × Y, v p.1 * v p.2 * R p) =
      (∑ y, v y * √(E y)) ^ 2 := by
    rw [Fintype.sum_prod_type, pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    dsimp [R]
    ring
  rw [h₁ R, h₂ R, hprod] at hcs
  have hb : ∑ p, μ p * A p ≤ (∑ y, v y * √(E y)) ^ 2 := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (sq_nonneg _)
    simpa only [pow_two] using hcs
  refine (norm_sum_le _ _).trans ?_
  convert hb using 1
  apply Finset.sum_congr rfl
  intro p _
  simp [A, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ p)]

end Green17
