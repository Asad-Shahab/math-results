module
public import Green17.HybridThirdMoment

public section
open MeasureTheory
namespace Green17

theorem three_sum_fourth_le (a b c : ℝ) : (a+b+c)^4 ≤ 27*(a^4+b^4+c^4) := by
  have hc (x y z : ℝ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
    nlinarith only [sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (x-z)]
  calc
    _ = ((a+b+c)^2)^2 := by ring
    _ ≤ (3*(a^2+b^2+c^2))^2 := pow_le_pow_left₀ (sq_nonneg _) (hc a b c) 2
    _ = 9*(a^2+b^2+c^2)^2 := by ring
    _ ≤ 9*(3*((a^2)^2+(b^2)^2+(c^2)^2)) :=
      mul_le_mul_of_nonneg_left (hc _ _ _) (by norm_num)
    _ = _ := by ring

/-- Marginal fourth estimates control the three-role scalar replacement
without any independence assumption among the three roles. -/
theorem integral_three_sum_fourth_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a b c : X → ℝ) (hm : AEStronglyMeasurable (fun x => (a x+b x+c x)^4) μ)
    (ha : Integrable (fun x => (a x)^4) μ)
    (hb : Integrable (fun x => (b x)^4) μ)
    (hc : Integrable (fun x => (c x)^4) μ) :
    (∫ x, (a x+b x+c x)^4 ∂μ) ≤
      27*((∫ x, (a x)^4 ∂μ)+(∫ x, (b x)^4 ∂μ)+(∫ x, (c x)^4 ∂μ)) := by
  have hdom : ∀ᵐ x ∂μ, ‖(a x+b x+c x)^4‖ ≤ 27*((a x)^4+(b x)^4+(c x)^4) := by
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact three_sum_fourth_le _ _ _
  have hsum := ((ha.add hb).add hc).const_mul 27
  have ht := hsum.mono' hm hdom
  calc
    _ ≤ ∫ x, 27*((a x)^4+(b x)^4+(c x)^4) ∂μ := by
      exact integral_mono_ae ht hsum
        (Filter.Eventually.of_forall fun x => three_sum_fourth_le _ _ _)
    _ = _ := by
      rw [integral_const_mul]
      exact congrArg (fun t : ℝ => 27*t) <|
        (integral_add (ha.add hb) hc).trans <|
          congrArg (fun t : ℝ => t + ∫ x, (c x)^4 ∂μ) (integral_add ha hb)

#print axioms integral_three_sum_fourth_le
end Green17
