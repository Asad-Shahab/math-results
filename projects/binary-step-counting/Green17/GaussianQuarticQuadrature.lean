module
public import Green17.HermiteGaussian
public import Mathlib.Tactic.FinCases

public section
open scoped BigOperators
open MeasureTheory ProbabilityTheory Polynomial
namespace Green17

@[expose] noncomputable def quarticGaussAtom (i : Fin 3) : ℝ :=
  if i = 0 then 0 else if i = 1 then Real.sqrt 3 else -Real.sqrt 3

@[expose] noncomputable def quarticGaussWeight (i : Fin 3) : ℝ :=
  if i = 0 then 2/3 else 1/6

theorem quarticGaussWeight_lb (i : Fin 3) : 1/6 ≤ quarticGaussWeight i := by
  by_cases h : i = 0 <;> norm_num [quarticGaussWeight, h]

private theorem H_one (x : ℝ) : HermiteGaussian.H 1 x = x := by
  simp [HermiteGaussian.H, hermite_one]

private theorem H_two (x : ℝ) : HermiteGaussian.H 2 x = x^2 - 1 := by
  simp [HermiteGaussian.H, show (2:ℕ) = 1+1 by decide, hermite_succ 1,
    hermite_one, pow_two]

theorem gaussianStandard_integrable_pow (k : ℕ) :
    Integrable (fun x : ℝ => x^k) (gaussianReal 0 1) := by
  simpa using (HermiteGaussian.integrable_poly_standard ((Polynomial.X : ℝ[X])^k))

private theorem gaussianMoment_one : (∫ x : ℝ, x ∂gaussianReal 0 1) = 0 := by
  simpa only [H_one, show (1:ℕ) ≠ 0 by decide, if_false] using
    HermiteGaussian.integral_H_standard 1

private theorem gaussianMoment_two : (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 := by
  simpa only [H_one, ← pow_two, if_true, Nat.factorial_one, Nat.cast_one] using
    HermiteGaussian.integral_H_mul_standard 1 1

private theorem gaussianMoment_three : (∫ x : ℝ, x^3 ∂gaussianReal 0 1) = 0 := by
  have h :
      (fun x : ℝ => x^3) = fun x => HermiteGaussian.H 1 x * HermiteGaussian.H 2 x + x := by
    funext x
    rw [H_one, H_two]
    ring
  rw [h, integral_add (HermiteGaussian.integrable_H_mul_standard 1 2)
    (by simpa only [pow_one] using gaussianStandard_integrable_pow 1),
    HermiteGaussian.integral_H_mul_standard, gaussianMoment_one]
  norm_num

private theorem gaussianMoment_four : (∫ x : ℝ, x^4 ∂gaussianReal 0 1) = 3 := by
  have h : (fun x : ℝ => x^4) = fun x =>
      (HermiteGaussian.H 2 x * HermiteGaussian.H 2 x + 2*x^2) - 1 := by
    funext x
    rw [H_two]
    ring
  have htwo : Integrable (fun x : ℝ => 2*x^2) (gaussianReal 0 1) :=
    (gaussianStandard_integrable_pow 2).const_mul 2
  let F : ℝ → ℝ := fun x => HermiteGaussian.H 2 x * HermiteGaussian.H 2 x
  let G : ℝ → ℝ := fun x => 2*x^2
  have hF : Integrable F (gaussianReal 0 1) := HermiteGaussian.integrable_H_mul_standard 2 2
  rw [h]
  change (∫ x, (F + G) x - 1 ∂gaussianReal 0 1) = 3
  rw [integral_sub (hF.add htwo) (integrable_const 1)]
  change ((∫ x, F x + G x ∂gaussianReal 0 1) - ∫ x : ℝ, (1:ℝ) ∂gaussianReal 0 1) = 3
  rw [integral_add hF htwo]
  dsimp [F,G]
  rw [HermiteGaussian.integral_H_mul_standard, integral_const_mul, gaussianMoment_two, integral_const]
  norm_num

/-- Positive three-point quadrature for exactly the moments used in a
quartic estimate of a block-multilinear Gaussian polynomial. -/
theorem quarticGaussQuadrature (k : Fin 5) :
    (∑ i, quarticGaussWeight i * quarticGaussAtom i ^ k.val) =
      ∫ x : ℝ, x^k.val ∂gaussianReal 0 1 := by
  have hs : (Real.sqrt 3)^2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  fin_cases k
  · norm_num [Fin.sum_univ_three, quarticGaussWeight, quarticGaussAtom]
  · simpa only [Fin.val_one, pow_one, gaussianMoment_one] using
      (show (∑ i, quarticGaussWeight i * quarticGaussAtom i) = 0 by
        norm_num [Fin.sum_univ_three, quarticGaussWeight, quarticGaussAtom] )
  · simp only [gaussianMoment_two]
    norm_num [Fin.sum_univ_three, quarticGaussWeight, quarticGaussAtom]
  · simp only [gaussianMoment_three]
    norm_num [Fin.sum_univ_three, quarticGaussWeight, quarticGaussAtom]
    <;> ring
  · simp only [gaussianMoment_four]
    have h4 : (Real.sqrt 3)^4 = (9:ℝ) := by nlinarith [congrArg (fun x : ℝ => x^2) hs]
    have hm4 : (-Real.sqrt 3)^4 = (9:ℝ) := by
      calc
        _ = (Real.sqrt 3)^4 := by ring
        _ = _ := h4
    norm_num [Fin.sum_univ_three, quarticGaussWeight, quarticGaussAtom, h4, hm4]

theorem quarticGaussWeight_sum : ∑ i, quarticGaussWeight i = 1 := by
  norm_num [Fin.sum_univ_three, quarticGaussWeight]

theorem quarticGaussAtom_mean : ∑ i, quarticGaussWeight i * quarticGaussAtom i = 0 := by
  simpa only [Fin.val_one, pow_one, gaussianMoment_one] using quarticGaussQuadrature 1

theorem quarticGaussAtom_second : ∑ i, quarticGaussWeight i * quarticGaussAtom i ^ 2 = 1 := by
  have h := quarticGaussQuadrature 2
  change (∑ i, quarticGaussWeight i * quarticGaussAtom i ^ (2:ℕ)) =
    ∫ x : ℝ, x^(2:ℕ) ∂gaussianReal 0 1 at h
  exact h.trans gaussianMoment_two

#print axioms quarticGaussQuadrature
end Green17
