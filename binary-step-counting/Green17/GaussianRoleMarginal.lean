module
public import Green17.TernaryRoleGaussianGram
public import Green17.GaussianCoisometry

public section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace
namespace Green17

@[expose] noncomputable def matrixEuclideanMap {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] (M : Matrix B A ℝ) :
    EuclideanSpace ℝ A →L[ℝ] EuclideanSpace ℝ B :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

theorem matrixEuclideanMap_adjoint {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (M : Matrix B A ℝ) :
    (matrixEuclideanMap M).adjoint = matrixEuclideanMap Mᵀ := by
  unfold matrixEuclideanMap
  rw [← LinearMap.adjoint_toContinuousLinearMap, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.conjTranspose_eq_transpose_of_trivial M,
    Matrix.toLin_conjTranspose]

theorem matrixEuclideanMap_coisometry {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (M : Matrix B A ℝ)
    (hM : M*Mᵀ = 1) :
    (stdGaussian (EuclideanSpace ℝ A)).map (matrixEuclideanMap M) =
      stdGaussian (EuclideanSpace ℝ B) := by
  apply stdGaussian_map_coisometry
  intro t
  rw [matrixEuclideanMap_adjoint]
  change toLp 2 (M *ᵥ (Mᵀ *ᵥ t.ofLp)) = t
  rw [Matrix.mulVec_mulVec, hM, Matrix.one_mulVec, toLp_ofLp]

namespace PhaseHaar
/-- Each role projection of the common six-coordinate Gaussian is exactly a
two-dimensional standard Gaussian. The roles need not be independent. -/
theorem ternaryGaussian_role_marginal (j : Fin 3) :
    (stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)).map
      (matrixEuclideanMap (ternaryRoleGaussianMatrix j)ᵀ) =
        stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
  apply matrixEuclideanMap_coisometry
  rw [Matrix.transpose_transpose]
  exact ternaryRoleGaussian_isometry j

#print axioms ternaryGaussian_role_marginal
end PhaseHaar
end Green17
