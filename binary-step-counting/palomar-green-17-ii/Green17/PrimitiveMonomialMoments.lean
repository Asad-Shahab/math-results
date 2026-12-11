module
public import Green17.PrimitiveWickMoments

public section
open MeasureTheory Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct

variable {I J : Type*} (ιs : I → Type*)
variable [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

/-- Expected value of a finite Wick combination: only the empty words
survive. -/
noncomputable def wickFormalExpectation (terms : WickLinearCombination J) : ℝ := by
  classical
  exact (terms.map (fun t => t.1 * (if t.2 = [] then 1 else 0))).sum

noncomputable def covarianceMonomialMoment (K : J → J → ℝ) (L : List J) : ℝ :=
  wickFormalExpectation (monomialWickExpansion K L)

theorem primitiveWickLinear_integrable (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (terms : WickLinearCombination J) (i : I) :
    Integrable (fun x : ιs i → ℝ =>
      wickLinearEval (primitiveListCovariance ιs U D B)
        (fun j => chaos ((B j).val i).val.ofLp x) terms) (std (ιs i)) := by
  induction terms with
  | nil =>
    change Integrable (0 : (ιs i → ℝ) → ℝ) (std (ιs i))
    exact integrable_zero (ιs i → ℝ) ℝ (std (ιs i))
  | cons t L ih =>
    change Integrable ((fun x : ιs i → ℝ => t.1 * covarianceWick (primitiveListCovariance ιs U D B)
      (fun j => chaos ((B j).val i).val.ofLp x) t.2) +
      (fun x => wickLinearEval (primitiveListCovariance ιs U D B)
      (fun j => chaos ((B j).val i).val.ofLp x) L)) (std (ιs i))
    exact ((primitiveWick_integrable ιs U D hD B hB t.2 i).const_mul t.1).add ih

theorem primitiveWickLinear_mean_limit (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (terms : WickLinearCombination J) :
    Tendsto (fun i => ∫ x : ιs i → ℝ,
      wickLinearEval (primitiveListCovariance ιs U D B)
        (fun j => chaos ((B j).val i).val.ofLp x) terms ∂std (ιs i))
      (U : Filter I) (𝓝 (wickFormalExpectation terms)) := by
  classical
  induction terms with
  | nil =>
    simp only [wickLinearEval,List.map_nil,List.sum_nil,wickFormalExpectation,integral_zero]
    exact tendsto_const_nhds
  | cons t L ih =>
    have h (i : I) : (∫ x : ιs i → ℝ,
        wickLinearEval (primitiveListCovariance ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) (t::L) ∂std (ιs i)) =
        t.1 * (∫ x : ιs i → ℝ, covarianceWick (primitiveListCovariance ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) t.2 ∂std (ιs i)) +
        ∫ x : ιs i → ℝ, wickLinearEval (primitiveListCovariance ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) L ∂std (ιs i) := by
      change (∫ x : ιs i → ℝ, t.1 * covarianceWick (primitiveListCovariance ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) t.2 +
        wickLinearEval (primitiveListCovariance ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) L ∂std (ιs i)) = _
      rw [integral_add ((primitiveWick_integrable ιs U D hD B hB t.2 i).const_mul t.1)
          (primitiveWickLinear_integrable ιs U D hD B hB L i), integral_const_mul]
    simp_rw [h]
    exact ((primitiveWick_mean_limit ιs U D hD B hB t.2).const_mul t.1).add ih

/-- Every finite joint ordinary moment of represented primitive chaoses
converges to the same covariance-Wick value, regardless of physical grades. -/
theorem primitive_monomial_mean_limit (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (L : List J) :
    Tendsto (fun i => ∫ x : ιs i → ℝ,
      (L.map (fun j => chaos ((B j).val i).val.ofLp x)).prod ∂std (ιs i))
      (U : Filter I) (𝓝 (covarianceMonomialMoment (primitiveListCovariance ιs U D B) L)) := by
  have h := primitiveWickLinear_mean_limit ιs U D hD B hB
    (monomialWickExpansion (primitiveListCovariance ιs U D B) L)
  simpa only [monomialWickExpansion_eval, covarianceMonomialMoment] using h

#print axioms primitive_monomial_mean_limit
end Green17.SymmetricChaos
