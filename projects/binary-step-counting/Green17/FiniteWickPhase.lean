module
public import Green17.PrimitiveWeakLimit
public import Green17.WickPolynomialContinuity
public import Green17.PhaseL2Transfer

public section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct

variable {I J : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
variable [Fintype J] [DecidableEq J]

theorem primitiveWick_phase_tendsto (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (L : List J) (t : ℝ) :
    Tendsto (fun i => ∫ x, smoothPhase t
      ((canonicalListWickL2 D (fun j => ((B j).val i).val.ofLp) L) x) ∂std (ιs i))
      (U : Filter I) (𝓝 (∫ z : EuclideanSpace ℝ J, smoothPhase t
        (covarianceWick (primitiveListCovariance ιs U D B) z.ofLp L)
        ∂multivariateGaussian 0 (Matrix.of (primitiveListCovariance ιs U D B)))) := by
  let P : EuclideanSpace ℝ J → ℝ := fun z =>
    covarianceWick (primitiveListCovariance ιs U D B) z.ofLp L
  have hP : Continuous P := continuous_covarianceWick_comp _ _ (fun j => by fun_prop) _
  have hmain := primitiveVector_phase_tendsto ιs U D hD B hB P hP t
  obtain ⟨F,_,hae,hclose⟩ := primitiveWickPolynomial_approx ιs U D hD B hB L
  let W (i : I) := canonicalListWickL2 D (fun j => ((B j).val i).val.ofLp) L
  let A (i : I) := ∫ x, smoothPhase t (W i x) ∂std (ιs i)
  let C (i : I) := ∫ x : ιs i → ℝ, smoothPhase t (P (primitiveVector ιs D B i x)) ∂std (ιs i)
  have hsmall : Tendsto (fun i => C i - A i) (U : Filter I) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have hb : Tendsto (fun i => ‖t‖ * ‖F i - W i‖) (U : Filter I) (𝓝 0) := by
      simpa using hclose.const_mul ‖t‖
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hb
    refine .of_forall fun i => ?_
    letI : IsProbabilityMeasure (std (ιs i)) := inferInstanceAs
      (IsProbabilityMeasure (Measure.pi (fun _ : ιs i => gaussianReal 0 1)))
    have he : (∫ x, smoothPhase t (F i x) ∂std (ιs i)) = C i := by
      apply integral_congr_ae
      filter_upwards [hae i] with x hx
      exact congrArg (smoothPhase t) hx
    change ‖C i - A i‖ ≤ _
    rw [← he]
    exact norm_integral_smoothPhase_sub_le t (F i) (W i)
  have h := hmain.sub hsmall
  change Tendsto (fun i => C i - (C i - A i)) _ _ at h
  simpa [A, W] using h

#print axioms primitiveWick_phase_tendsto
end Green17.SymmetricChaos
