module
public import Green17.FiniteIIDGaussianCLT
public import Green17.GaussianRoleMoments

public section
open MeasureTheory ProbabilityTheory WithLp Matrix
open scoped BigOperators RealInnerProductSpace
namespace Green17.GaussianCounting
open Green17

variable {A J : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A]
variable [MeasurableSingletonClass A] [Fintype J] [DecidableEq J]
variable (μ : Measure A) [IsProbabilityMeasure μ]
variable (Y : A → EuclideanSpace ℝ J)

theorem finiteIIDGaussian_row (j : J) (x : EuclideanSpace ℝ A) :
    matrixEuclideanMap (finiteIIDGaussianMatrix μ Y) x j =
      ⟪toLp 2 (fun a => (finiteIIDGaussianMatrix μ Y) j a), x⟫ := by
  change ((finiteIIDGaussianMatrix μ Y) *ᵥ x.ofLp) j = _
  simp [Matrix.mulVec,dotProduct,PiLp.inner_apply,Real.inner_apply,mul_comm]

instance finiteIIDGaussian_isGaussian : IsGaussian (finiteIIDGaussianLaw μ Y : Measure (EuclideanSpace ℝ J)) := by
  change IsGaussian ((stdGaussian (EuclideanSpace ℝ A)).map (matrixEuclideanMap (finiteIIDGaussianMatrix μ Y)))
  infer_instance

theorem finiteIIDGaussian_centered (j : J) :
    (∫ x : EuclideanSpace ℝ J, x j ∂(finiteIIDGaussianLaw μ Y : Measure (EuclideanSpace ℝ J))) = 0 := by
  let L := matrixEuclideanMap (finiteIIDGaussianMatrix μ Y)
  change (∫ x : EuclideanSpace ℝ J, x j ∂((stdGaussian (EuclideanSpace ℝ A)).map L)) = _
  rw [integral_map L.continuous.aemeasurable (by fun_prop)]
  simp_rw [show ∀ x, L x j = _ from finiteIIDGaussian_row μ Y j]
  exact stdGaussian_linear_mean _

/-- Every second moment of the limiting Gaussian equals the corresponding
moment of the centered finite sample, including singular directions. -/
theorem finiteIIDGaussian_second (j k : J) :
    (∫ x : EuclideanSpace ℝ J, x j * x k ∂(finiteIIDGaussianLaw μ Y : Measure (EuclideanSpace ℝ J))) =
      ∫ a, Y a j * Y a k ∂μ := by
  let L := matrixEuclideanMap (finiteIIDGaussianMatrix μ Y)
  change (∫ x : EuclideanSpace ℝ J, x j * x k ∂((stdGaussian (EuclideanSpace ℝ A)).map L)) = _
  rw [integral_map L.continuous.aemeasurable (by fun_prop)]
  simp_rw [show ∀ x j, L x j = _ from fun x j => finiteIIDGaussian_row μ Y j x]
  rw [stdGaussian_linear_second,PiLp.inner_apply,integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro a _
  simp only [finiteIIDGaussianMatrix,ofLp_toLp,Real.inner_apply,smul_eq_mul]
  have h : (Real.sqrt (μ.real {a}))^2 = μ.real {a} := Real.sq_sqrt measureReal_nonneg
  linear_combination (Y a j * Y a k) * h

#print axioms finiteIIDGaussian_second
end Green17.GaussianCounting
