module
public import Green17.GaussianRoleMarginal
public import Green17.GaussianSiteQuadrature
public import Mathlib.Probability.Distributions.Gaussian.Fernique

public section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace BigOperators
namespace Green17

theorem stdGaussian_linear_mean {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (a : E) :
    (∫ x, ⟪a,x⟫ ∂stdGaussian E) = 0 :=
  integral_strongDual_stdGaussian (innerSL ℝ a)

theorem stdGaussian_linear_second {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (a b : E) :
    (∫ x, ⟪a,x⟫*⟪b,x⟫ ∂stdGaussian E) = ⟪a,b⟫ := by
  have h := covarianceBilin_apply (μ := stdGaussian E) IsGaussian.memLp_two_id a b
  simp only [covarianceBilin_stdGaussian, id_eq, integral_id_stdGaussian] at h
  simp only [sub_zero] at h
  exact h.symm

/-- Identify the target Euclidean standard Gaussian with the product law
already used in the verified mixed-role fourth-moment theorem. -/
theorem stdGaussian_finTwo_map_pair :
    (stdGaussian (EuclideanSpace ℝ (Fin 2))).map
      (fun x => MeasurableEquiv.finTwoArrow x.ofLp) = gaussianPairMeasure := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  exact (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq

namespace PhaseHaar

@[expose] noncomputable def ternaryGaussianScore (j : Fin 3) (k : Fin 2)
    (x : EuclideanSpace ℝ ternaryPhaseSupport) : ℝ :=
  (matrixEuclideanMap (ternaryRoleGaussianMatrix j)ᵀ x).ofLp k

theorem ternaryGaussianScore_eq_inner (j : Fin 3) (k : Fin 2)
    (x : EuclideanSpace ℝ ternaryPhaseSupport) :
    ternaryGaussianScore j k x =
      ⟪toLp 2 (fun a => ternaryRoleGaussianMatrix j a k), x⟫ := by
  change ((ternaryRoleGaussianMatrix j)ᵀ *ᵥ x.ofLp) k = _
  simp [Matrix.mulVec, dotProduct, PiLp.inner_apply, Real.inner_apply, mul_comm]

theorem ternaryGaussianScore_memLp (j : Fin 3) (k : Fin 2) :
    MemLp (ternaryGaussianScore j k) 2 (stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)) := by
  have h : ternaryGaussianScore j k = fun x => ⟪toLp 2 (fun a => ternaryRoleGaussianMatrix j a k), x⟫ :=
    funext (ternaryGaussianScore_eq_inner j k)
  rw [h]
  apply MemLp.continuousLinearMap_comp
    (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)))
    (innerSL ℝ (toLp 2 (fun a => ternaryRoleGaussianMatrix j a k)))

theorem ternaryGaussianScore_mean (j : Fin 3) (k : Fin 2) :
    (∫ x, ternaryGaussianScore j k x ∂stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)) = 0 := by
  simp_rw [ternaryGaussianScore_eq_inner]
  exact stdGaussian_linear_mean _

/-- Actual cross-role Gaussian moments, not just equality of formal matrices,
match the six-atom ternary law. -/
theorem ternaryGaussianScore_second (j l : Fin 3) (k m : Fin 2) :
    (∫ x, ternaryGaussianScore j k x * ternaryGaussianScore l m x
        ∂stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)) =
      ∑ a : ternaryPhaseSupport,
        (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {a} *
          (ternaryNoiseScore k.succ (a.val j) * ternaryNoiseScore m.succ (a.val l)) := by
  simp_rw [ternaryGaussianScore_eq_inner]
  rw [stdGaussian_linear_second, ← ternaryRoleGaussianGram]
  simp [PiLp.inner_apply, Real.inner_apply, Matrix.mul_apply, mul_comm]

theorem ternaryGaussian_role_pair_marginal (j : Fin 3) :
    (stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)).map
      (fun x => MeasurableEquiv.finTwoArrow (matrixEuclideanMap (ternaryRoleGaussianMatrix j)ᵀ x).ofLp) =
        gaussianPairMeasure := by
  let f := matrixEuclideanMap (ternaryRoleGaussianMatrix j)ᵀ
  let g := fun x : EuclideanSpace ℝ (Fin 2) => MeasurableEquiv.finTwoArrow x.ofLp
  change (stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)).map (g ∘ f) = _
  rw [← Measure.map_map (by fun_prop : Measurable g) f.continuous.measurable]
  change ((stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)).map
    (matrixEuclideanMap (ternaryRoleGaussianMatrix j)ᵀ)).map g = _
  rw [ternaryGaussian_role_marginal]
  exact stdGaussian_finTwo_map_pair

#print axioms ternaryGaussianScore_second
#print axioms ternaryGaussian_role_pair_marginal
end PhaseHaar
end Green17
