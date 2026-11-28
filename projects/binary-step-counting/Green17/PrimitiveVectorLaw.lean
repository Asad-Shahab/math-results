module
public import Green17.PrimitiveGaussianPhaseLimit

public section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped BigOperators Topology RealInnerProductSpace MatrixOrder
namespace Green17.SymmetricChaos
open HermiteProduct

variable {I J : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
variable [Fintype J] [DecidableEq J]

@[expose] noncomputable def primitiveVector (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (i : I) (x : ιs i → ℝ) : EuclideanSpace ℝ J :=
  toLp 2 (fun j => chaos ((B j).val i).val.ofLp x)

theorem continuous_primitiveVector (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j))) (i : I) :
    Continuous (primitiveVector ιs D B i) := by
  unfold primitiveVector
  exact (PiLp.continuous_toLp 2 (fun _ : J => ℝ)).comp (continuous_pi fun j => continuous_chaos _)

@[expose] noncomputable def primitiveVectorLaw (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (i : I) : Measure (EuclideanSpace ℝ J) :=
  (std (ιs i)).map (primitiveVector ιs D B i)

instance primitiveVectorLaw_isProbabilityMeasure (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j))) (i : I) :
    IsProbabilityMeasure (primitiveVectorLaw ιs D B i) := by
  letI : IsProbabilityMeasure (std (ιs i)) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : ιs i => gaussianReal 0 1)))
  exact (Measure.isProbabilityMeasure_map_iff (continuous_primitiveVector ιs D B i).measurable.aemeasurable).2 inferInstance

theorem primitiveVectorLaw_charFun (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (i : I) (t : EuclideanSpace ℝ J) :
    charFun (primitiveVectorLaw ιs D B i) t =
      ∫ x : ιs i → ℝ, smoothPhase 1 (∑ j, t.ofLp j * chaos ((B j).val i).val.ofLp x) ∂std (ιs i) := by
  rw [charFun_apply, primitiveVectorLaw,
    integral_map (continuous_primitiveVector ιs D B i).measurable.aemeasurable (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with x
  simp [primitiveVector, smoothPhase, PiLp.inner_apply, mul_comm]

theorem referenceGaussian_charFun (S : Matrix J J ℝ) (t : EuclideanSpace ℝ J) :
    charFun (multivariateGaussian 0 S) t =
      ∫ x : J → ℝ, smoothPhase 1 (∑ j, t.ofLp j * ∑ k, CFC.sqrt S j k*x k) ∂std J := by
  rw [charFun_apply, multivariateGaussian]
  let M := CFC.sqrt S
  have hf : (fun x : EuclideanSpace ℝ J => 0 + Matrix.toEuclideanCLM (𝕜 := ℝ) M x) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M : EuclideanSpace ℝ J → EuclideanSpace ℝ J) := by
    funext x
    exact zero_add _
  change (∫ y, Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I)
    ∂(stdGaussian (EuclideanSpace ℝ J)).map (fun x => 0 + Matrix.toEuclideanCLM (𝕜 := ℝ) M x)) = _
  rw [hf, ← map_pi_eq_stdGaussian]
  rw [integral_map (Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous.measurable.aemeasurable
      (by fun_prop)]
  rw [integral_map (by fun_prop) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with x
  simp [Matrix.mulVec,dotProduct,PiLp.inner_apply,smoothPhase,M,mul_comm]

/-- Characteristic functions of the actual primitive-vector laws converge
pointwise to the centered multivariate Gaussian at the limiting covariance. -/
theorem primitiveVectorLaw_charFun_tendsto
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (t : EuclideanSpace ℝ J) :
    Tendsto (fun i => charFun (primitiveVectorLaw ιs D B i) t) (U : Filter I)
      (𝓝 (charFun (multivariateGaussian 0 (Matrix.of (primitiveListCovariance ιs U D B))) t)) := by
  simp_rw [primitiveVectorLaw_charFun, referenceGaussian_charFun]
  exact primitive_gaussian_phase_limit ιs U D hD B hB t.ofLp

#print axioms primitiveVectorLaw_charFun_tendsto
end Green17.SymmetricChaos
