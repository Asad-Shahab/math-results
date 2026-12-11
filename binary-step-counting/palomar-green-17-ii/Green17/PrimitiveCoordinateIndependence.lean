module
public import Green17.GaussianCoordinateGroups
public import Green17.ConcatGradeLimit
public import Green17.AmbientWickExpression

public section
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ProbabilityTheory
namespace Green17.SymmetricChaos

variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
variable (U : Ultrafilter I) (D : ℕ → ℕ) (B : ∀ j, GradeFamilies ιs (D j))
variable (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : AmbientMarginals ιs U D B ν)

include hν

theorem primitiveCoordinateLaws : HasGaussianCoordinateLaws ν (primitiveListCovariance ιs U D B) :=
  hν

theorem primitiveCoordinateLaws_indep_groups {T : Type} {S : T → Type}
    (f : ∀ t, S t → ℕ)
    (hz : ∀ t t', t ≠ t' → ∀ (a : S t) (b : S t'),
      primitiveListCovariance ιs U D B (f t a) (f t' b) = 0) :
    iIndepFun (fun t (x : ℕ → ℝ) j => x (f t j)) (ν : Measure (ℕ → ℝ)) := by
  apply gaussianCoordinateLaws_indep_groups ν (primitiveListCovariance ιs U D B)
    (primitiveCoordinateLaws ιs U D B ν hν) ?_ f hz
  intro g
  exact primitive_covariance_posSemidef ιs U (D ∘ g) (fun j => B (g j))

#print axioms primitiveCoordinateLaws_indep_groups
end Green17.SymmetricChaos
