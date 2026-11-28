module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Finite weighted loss inequalities for the variational replacement of Section 2. -/

public section

open scoped BigOperators

namespace Green17

/-- Clamping an approximant to the unit interval. -/
@[expose] def clamp01 (x : ℝ) : ℝ := min 1 (max 0 x)

theorem clamp01_mem (x : ℝ) : 0 ≤ clamp01 x ∧ clamp01 x ≤ 1 := by
  exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

/-- Clamping cannot worsen squared error against a target in the unit interval. -/
theorem sq_error_clamp01_le {f x : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    (f - clamp01 x) ^ 2 ≤ (f - x) ^ 2 := by
  rcases le_or_gt x 0 with hx | hx
  · have hc : clamp01 x = 0 := by simp [clamp01, max_eq_left hx]
    rw [hc, sub_zero]
    exact pow_le_pow_left₀ h0 (by linarith) 2
  · rcases le_or_gt x 1 with h | h
    · have hc : clamp01 x = x := by simp [clamp01, max_eq_right hx.le, min_eq_right h]
      rw [hc]
    · have hc : clamp01 x = 1 := by simp [clamp01, max_eq_right hx.le, min_eq_left h.le]
      rw [hc]
      calc
        (f - 1) ^ 2 = (1 - f) ^ 2 := by ring
        _ ≤ (x - f) ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr h1) (by linarith) 2
        _ = (f - x) ^ 2 := by ring

/-- A bounded witness of correlation at least δ/2 and weighted square mass
at most one improves the loss by at least δ²/4 after a clipped step of size δ/2. -/
theorem clipped_square_loss_decrease {I : Type*} (s : Finset I) (p f h W : I → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) (δ : ℝ) (hδ : 0 < δ)
    (hcorr : δ / 2 ≤ ∑ i ∈ s, p i * ((f i - h i) * W i))
    (hW : ∑ i ∈ s, p i * (W i) ^ 2 ≤ 1) :
    ∑ i ∈ s, p i * (f i - clamp01 (h i + (δ / 2) * W i)) ^ 2 ≤
      (∑ i ∈ s, p i * (f i - h i) ^ 2) - δ ^ 2 / 4 := by
  calc
    _ ≤ ∑ i ∈ s, p i * (f i - (h i + (δ / 2) * W i)) ^ 2 := by
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (sq_error_clamp01_le (hf i hi).1 (hf i hi).2) (hp i hi)
    _ = (∑ i ∈ s, p i * (f i - h i) ^ 2) -
        δ * (∑ i ∈ s, p i * ((f i - h i) * W i)) +
        (δ / 2) ^ 2 * (∑ i ∈ s, p i * (W i) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_left hcorr hδ.le
      have h2 := mul_le_mul_of_nonneg_left hW (sq_nonneg (δ / 2))
      nlinarith only [h1, h2]

/-- The finite quadratic identity used to show the structured near-minimizers
are Cauchy in the common limit law. -/
theorem weighted_square_loss_parallelogram {I : Type*} (s : Finset I)
    (p f h g : I → ℝ) :
    (∑ i ∈ s, p i * (h i - g i) ^ 2) =
      2 * (∑ i ∈ s, p i * (f i - h i) ^ 2) +
      2 * (∑ i ∈ s, p i * (f i - g i) ^ 2) -
      4 * (∑ i ∈ s, p i * (f i - (h i + g i) / 2) ^ 2) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end Green17
