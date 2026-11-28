module
public import Green17.PhaseGaussianTail

public section
open MeasureTheory ProbabilityTheory Filter WithLp Matrix
open scoped BigOperators Topology InnerProductSpace MatrixOrder
namespace Green17.SymmetricChaos
open HermiteProduct

variable {I J : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
variable [Fintype J] [DecidableEq J]

/-- The primitive vector converges jointly in every linear characteristic
test to the common Gaussian Gram model, including singular covariance. -/
theorem primitive_gaussian_phase_limit
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (c : J → ℝ) :
    let S := Matrix.of (primitiveListCovariance ιs U D B)
    Tendsto (fun i => ∫ x : ιs i → ℝ, smoothPhase 1 (∑ j, c j * chaos ((B j).val i).val.ofLp x)
        ∂std (ιs i)) (U : Filter I)
      (𝓝 (∫ x : J → ℝ, smoothPhase 1 (∑ j, c j * ∑ k, CFC.sqrt S j k*x k) ∂std J)) := by
  dsimp only
  letI : ∀ i, IsProbabilityMeasure (std (ιs i)) :=
    fun i => inferInstanceAs (IsProbabilityMeasure (Measure.pi
      (fun _ : ιs i => gaussianReal 0 1)))
  letI : IsProbabilityMeasure (std J) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : J => gaussianReal 0 1)))
  let S := Matrix.of (primitiveListCovariance ιs U D B)
  let f (i : I) (x : ιs i → ℝ) := ∑ j, c j * chaos ((B j).val i).val.ofLp x
  let g (x : J → ℝ) := ∑ j, c j * ∑ k, CFC.sqrt S j k*x k
  change Tendsto (fun i => ∫ x, smoothPhase 1 (f i x) ∂std (ιs i))
    (U : Filter I) (𝓝 (∫ x, smoothPhase 1 (g x) ∂std J))
  have hf (i : I) (p : ℕ) : Integrable (fun x => (f i x)^p) (std (ιs i)) :=
    finiteLinearPower_integrable c _ p
      (fun u => primitive_monomial_integrable ιs U D hD B hB (List.ofFn u) i)
  have hg (p : ℕ) : Integrable (fun x => (g x)^p) (std J) :=
    finiteLinearPower_integrable c _ p
      (fun u => linear_gaussian_monomial_integrable (CFC.sqrt S) (List.ofFn u))
  have hge : Integrable (fun x => Real.exp (2*|g x|)) (std J) := by
    let v (k : J) := ∑ j, c j*CFC.sqrt S j k
    have he (x : J → ℝ) : g x = ∑ k, v k*x k := by
      dsimp [g,v]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    simpa only [← he] using gaussianLinear_exp_abs_integrable v
  apply tendsto_phase_integral_of_moments (fun i => ιs i → ℝ) (fun i => std (ιs i)) f g hf hg
  · exact fun p => primitive_projection_moment_limit ιs U D hD B hB c p
  · exact expMoment_taylor_tail g hge hg

#print axioms primitive_gaussian_phase_limit
end Green17.SymmetricChaos
