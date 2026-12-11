module
public import Green17.GaussianCoordinateGroups
public import Mathlib.Probability.Distributions.Gaussian.Fernique

public section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators ProbabilityTheory RealInnerProductSpace
namespace Green17.SymmetricChaos

variable {J : Type} [Fintype J] [DecidableEq J]

theorem multivariateGaussian_zero_linear_relation (S : Matrix J J ℝ) (hS : S.PosSemidef)
    (t : EuclideanSpace ℝ J) (hz : t.ofLp ⬝ᵥ (S *ᵥ t.ofLp) = 0) :
    ∀ᵐ z ∂multivariateGaussian 0 S, inner ℝ t z = 0 := by
  let P := multivariateGaussian (0 : EuclideanSpace ℝ J) S
  let L : EuclideanSpace ℝ J →L[ℝ] ℝ := innerSL ℝ t
  have hLp : MemLp L 2 P := L.comp_memLp' (IsGaussian.memLp_two_id (μ := P))
  have hvar : Var[L; P] = 0 := by
    change Var[fun u => inner ℝ t u; P] = 0
    rw [← covarianceBilin_self IsGaussian.memLp_two_id, covarianceBilin_multivariateGaussian hS]
    exact hz
  have hm : ∫ z, L z ∂P = 0 := by
    rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
      integral_id_multivariateGaussian, map_zero]
  have ha := ae_eq_integral_of_variance_eq_zero hLp hvar
  change (∀ᵐ z ∂P, L z = ∫ z, L z ∂P) at ha
  rw [hm] at ha
  simpa only [L,innerSL_apply_apply] using ha

/-- Zero variance of a finite linear combination gives the actual almost-sure
identity in the same countable process, including singular covariances. -/
theorem gaussianCoordinateLaws_linear_relation
    (ν : ProbabilityMeasure (ℕ → ℝ)) (K : ℕ → ℕ → ℝ) (hν : HasGaussianCoordinateLaws ν K)
    (f : J → ℕ) (t : J → ℝ)
    (hS : (Matrix.of fun a b => K (f a) (f b)).PosSemidef)
    (hz : t ⬝ᵥ ((Matrix.of fun a b => K (f a) (f b)) *ᵥ t) = 0) :
    ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∑ j, t j * x (f j) = 0 := by
  let g (x : ℕ → ℝ) : EuclideanSpace ℝ J := toLp 2 (fun j => x (f j))
  have hg : Continuous g := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => continuous_apply _)
  have h := multivariateGaussian_zero_linear_relation _ hS (toLp 2 t) hz
  have hmap : (ν : Measure (ℕ → ℝ)).map g =
      multivariateGaussian 0 (Matrix.of fun a b => K (f a) (f b)) := hν J f
  rw [← hmap] at h
  have h' := ae_of_ae_map hg.measurable.aemeasurable h
  filter_upwards [h'] with x hx
  simpa [PiLp.inner_apply,Real.inner_apply,g,mul_comm] using hx

#print axioms gaussianCoordinateLaws_linear_relation
end Green17.SymmetricChaos
