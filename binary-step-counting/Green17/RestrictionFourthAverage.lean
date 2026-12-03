module
public import Green17.SwapCoordinates

/-! Fourth moment Cauchy–Schwarz on a finite probability space. -/
public section
open scoped BigOperators
namespace Green17

/-- For a finite probability law, the product bound on a fourth power
may be integrated by Cauchy–Schwarz and concavity of the square root. -/
theorem sum_fourth_le_sum_mul_sum_of_pointwise {J : Type*} (s : Finset J)
    (w a b c : J → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j)
    (hw1 : ∑ j ∈ s, w j = 1)
    (ha : ∀ j ∈ s, 0 ≤ a j) (hb : ∀ j ∈ s, 0 ≤ b j) (hc : ∀ j ∈ s, 0 ≤ c j)
    (h : ∀ j ∈ s, a j ^ 4 ≤ b j * c j) :
    (∑ j ∈ s, w j * a j) ^ 4 ≤
      (∑ j ∈ s, w j * b j) * (∑ j ∈ s, w j * c j) := by
  have hpoint (j) (hj : j ∈ s) : a j ^ 2 ≤ √(b j) * √(c j) := by
    apply le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt (hb j hj), Real.sq_sqrt (hc j hj)]
    convert h j hj using 1; ring
  have hm := sum_sq_le_sum_mul_sum_of_pointwise s w a (fun j => √(b j))
    (fun j => √(c j)) hw ha (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _) hpoint
  have hsqrt (x : J → ℝ) (hx : ∀ j ∈ s, 0 ≤ x j) :
      (∑ j ∈ s, w j * √(x j)) ^ 2 ≤ ∑ j ∈ s, w j * x j := by
    have hx' := sum_sq_le_sum_mul_sum_of_pointwise s w (fun j => √(x j)) x (fun _ => 1)
      hw (fun _ _ => Real.sqrt_nonneg _) hx (fun _ _ => zero_le_one)
      (fun j hj => by rw [Real.sq_sqrt (hx j hj), mul_one])
    simpa only [mul_one, hw1] using hx'
  have hb' := hsqrt b hb
  have hc' := hsqrt c hc
  calc
    _ = ((∑ j ∈ s, w j * a j) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ j ∈ s, w j * √(b j)) * (∑ j ∈ s, w j * √(c j))) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hm 2
    _ = _ := by rw [mul_pow]
    _ ≤ _ := mul_le_mul hb' hc' (sq_nonneg _)
      (Finset.sum_nonneg (fun j hj => mul_nonneg (hw j hj) (hb j hj)))


/-- Average many restricted correlations even if their mixed swap quantities
came from different surviving coordinate sets. -/
theorem correlation_fourth_le_of_restricted_swaps {J : Type*} (s : Finset J)
    (q B C M : J → ℝ) (z : J → ℂ) (hq : ∀ j ∈ s, 0 ≤ q j) (hq1 : ∑ j ∈ s, q j = 1)
    (hB : ∀ j ∈ s, 0 ≤ B j) (hC : ∀ j ∈ s, 0 ≤ C j)
    (hlocal : ∀ j ∈ s, ‖z j‖ ^ 2 ≤ M j)
    (hmix : ∀ j ∈ s, M j ^ 2 ≤ B j * C j) :
    ‖∑ j ∈ s, (q j : ℂ) * z j‖ ^ 4 ≤
      (∑ j ∈ s, q j * B j) * (∑ j ∈ s, q j * C j) := by
  have hN : ‖∑ j ∈ s, (q j : ℂ) * z j‖ ≤ ∑ j ∈ s, q j * ‖z j‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun j hj => by
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hq j hj)]
  have hp (j) (hj : j ∈ s) : ‖z j‖ ^ 4 ≤ B j * C j := by
    calc
      _ = (‖z j‖ ^ 2) ^ 2 := by ring
      _ ≤ M j ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (hlocal j hj) 2
      _ ≤ _ := hmix j hj
  exact (pow_le_pow_left₀ (norm_nonneg _) hN 4).trans
    (sum_fourth_le_sum_mul_sum_of_pointwise s q _ B C hq hq1
      (fun j _ => norm_nonneg _) hB hC hp)

end Green17
