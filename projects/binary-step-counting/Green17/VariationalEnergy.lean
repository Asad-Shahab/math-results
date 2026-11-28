module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! Finite real energy improvement, with clamping to the target's pointwise range. -/

public section

open scoped BigOperators

namespace Green17

/-- Projection onto the unit interval. -/
def clampUnit (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clampUnit_nonneg (x : ℝ) : 0 ≤ clampUnit x :=
  le_max_left _ _

theorem clampUnit_le_one (x : ℝ) : clampUnit x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

theorem sq_sub_clampUnit_le {f x : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    (f - clampUnit x)^2 ≤ (f - x)^2 := by
  by_cases hx0 : 0 ≤ x
  · by_cases hx1 : x ≤ 1
    · simp [clampUnit, min_eq_right hx1, max_eq_right hx0]
    · have hx : 1 ≤ x := le_of_lt (lt_of_not_ge hx1)
      rw [clampUnit, min_eq_left hx, max_eq_right (by norm_num)]
      nlinarith [mul_nonneg (show 0 ≤ x - 1 by linarith) (show 0 ≤ x + 1 - 2 * f by linarith)]
  · have hx : x ≤ 0 := le_of_lt (lt_of_not_ge hx0)
    rw [clampUnit, min_eq_right (by linarith : x ≤ 1), max_eq_left hx]
    nlinarith [mul_nonneg (show 0 ≤ -x by linarith) (show 0 ≤ 2 * f - x by linarith)]

theorem clampUnit_energy_improvement {Ω : Type*} [Fintype Ω]
    (w f h g : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    {d : ℝ} (hd : 0 ≤ d)
    (hcorr : d / 2 ≤ ∑ x, w x * ((f x - h x) * g x))
    (hbudget : (∑ x, w x * (g x)^2) ≤ 1) :
    (∑ x, w x * (f x - clampUnit (h x + (d / 2) * g x))^2) ≤
      (∑ x, w x * (f x - h x)^2) - d^2 / 4 := by
  calc
    _ ≤ ∑ x, w x * (f x - (h x + (d / 2) * g x))^2 :=
      Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (sq_sub_clampUnit_le (hf0 x) (hf1 x)) (hw x)
    _ = (∑ x, w x * (f x - h x)^2) -
        d * (∑ x, w x * ((f x - h x) * g x)) +
        (d / 2)^2 * (∑ x, w x * (g x)^2) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_left hcorr hd
      have h₂ := mul_le_mul_of_nonneg_left hbudget (sq_nonneg (d / 2))
      nlinarith

/-- The midpoint identity used to show near-minimizers are Cauchy in squared distance. -/
theorem energy_midpoint_identity {Ω : Type*} [Fintype Ω] (w f g h : Ω → ℝ) :
    (∑ x, w x * (g x - h x)^2) =
      2 * (∑ x, w x * (f x - g x)^2) +
      2 * (∑ x, w x * (f x - h x)^2) -
      4 * (∑ x, w x * (f x - (g x + h x) / 2)^2) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

end Green17
