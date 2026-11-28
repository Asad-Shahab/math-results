module
public import Green17.FiniteWickLinear
public import Green17.PrimitivePolynomialMoments

public section
open MeasureTheory Filter MvPolynomial Matrix WithLp
open scoped BigOperators Topology MatrixOrder InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct

theorem lp2_norm_sq_eq_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (f : Ω →₂[μ] ℝ) : ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial, pow_two]

variable {I J : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
variable [Fintype J] [DecidableEq J]

/-- The finite Wick span preserves the physical L² norm in the common Gaussian
reference. Using all polynomial moments is essential for this unbounded test. -/
theorem canonicalWickLinear_norm_limit (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (T : WickLinearCombination J) :
    let K := primitiveListCovariance ιs U D B
    let S := Matrix.of K
    Tendsto (fun i => ‖canonicalWickLinear ιs D B i T‖) (U : Filter I)
      (𝓝 (Real.sqrt (∫ x : J → ℝ, (wickLinearEval K (fun j => ∑ k, CFC.sqrt S j k*x k) T)^2
        ∂std J))) := by
  dsimp only
  let K := primitiveListCovariance ιs U D B
  let S := Matrix.of K
  let z (x : J → ℝ) (j : J) := ∑ k, CFC.sqrt S j k * x k
  let L := Real.sqrt (∫ x : J → ℝ, (wickLinearEval K (z x) T)^2 ∂std J)
  change Tendsto _ _ (𝓝 L)
  obtain ⟨F,_,hae,hδ⟩ := primitiveWickLinear_approx ιs U D hD B hB T
  let W (i : I) := canonicalWickLinear ιs D B i T
  have hp := (primitive_polynomial_mean_limit ιs U D hD B hB ((wickLinearPoly K T)^2)).2.2
  simp only [map_pow,eval_wickLinearPoly] at hp
  have he (i : I) : (∫ x : ιs i → ℝ,
        (wickLinearEval K (fun j => chaos ((B j).val i).val.ofLp x) T)^2 ∂std (ιs i)) = ‖F i‖^2 := by
    rw [lp2_norm_sq_eq_integral_sq]
    apply integral_congr_ae
    filter_upwards [hae i] with x hx
    rw [hx]
  simp_rw [he] at hp
  have hf : Tendsto (fun i => ‖F i‖) (U : Filter I) (𝓝 L) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hp
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h
  have hsmall : Tendsto (fun i => ‖F i‖ - ‖W i‖) (U : Filter I) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hδ
    exact Eventually.of_forall fun i => abs_norm_sub_norm_le (F i) (W i)
  simpa [W] using hf.sub hsmall

#print axioms canonicalWickLinear_norm_limit
end Green17.SymmetricChaos
