module
public import Green17.ConditionalHybrid
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

public section
open MeasureTheory
namespace Green17

/-- Fourth-moment control converts variance into the third-moment error in the
scalar replacement, for both discrete and Gaussian blocks. -/
theorem integral_third_le_influence {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (f : X → ℝ) {C I : ℝ}
    (hf : MemLp (fun x => |f x|) (ENNReal.ofReal 2) μ)
    (hf₂ : MemLp (fun x => (f x)^2) (ENNReal.ofReal 2) μ)
    (hC : 0 ≤ C) (hI : 0 ≤ I)
    (hvar : (∫ x, (f x)^2 ∂μ) ≤ I)
    (hfourth : (∫ x, (f x)^4 ∂μ) ≤ C^2 * I^2) :
    (∫ x, |f x|^3 ∂μ) ≤ C * (I * Real.sqrt I) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq
    (Filter.Eventually.of_forall fun x => abs_nonneg (f x))
    (Filter.Eventually.of_forall fun x => sq_nonneg (f x)) hf hf₂
  simp only [← Real.sqrt_eq_rpow] at hh
  have heq : (fun x => |f x| * (f x)^2) = fun x => |f x|^3 := by
    funext x
    calc
      _ = |f x| * |f x|^2 := by rw [sq_abs]
      _ = _ := by ring
  simp only [Real.rpow_two, sq_abs, ← pow_mul, Nat.reduceMul, heq] at hh
  calc
    _ ≤ Real.sqrt (∫ x, (f x)^2 ∂μ) * Real.sqrt (∫ x, (f x)^4 ∂μ) := hh
    _ ≤ Real.sqrt I * Real.sqrt (C^2 * I^2) :=
      mul_le_mul (Real.sqrt_le_sqrt hvar) (Real.sqrt_le_sqrt hfourth)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [← mul_pow, Real.sqrt_sq (mul_nonneg hC hI)]
      ring

#print axioms integral_third_le_influence
end Green17
