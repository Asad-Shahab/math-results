module
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

public section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace Green17

/-- Orthogonal projections and any coisometry send a standard Gaussian to
a standard Gaussian on the target, with no equality of dimensions needed. -/
theorem stdGaussian_map_coisometry {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (L : E →L[ℝ] F) (hL : ∀ t : F, L (L.adjoint t) = t) :
    (stdGaussian E).map L = stdGaussian F := by
  apply Measure.ext_of_charFun
  funext t
  have hpair (x : E) : ⟪L x, t⟫ = ⟪x, L.adjoint t⟫ :=
    (L.adjoint_inner_right x t).symm
  have hn : ‖L.adjoint t‖^2 = ‖t‖^2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← hpair, hL]
  calc
    _ = charFun (stdGaussian E) (L.adjoint t) := by
      rw [charFun_apply, charFun_apply, integral_map L.continuous.aemeasurable (by fun_prop)]
      simp_rw [hpair]
    _ = _ := by
      rw [charFun_stdGaussian, charFun_stdGaussian]
      exact congrArg Complex.exp (by exact_mod_cast (congrArg (fun u : ℝ => -u/2) hn))

#print axioms stdGaussian_map_coisometry
end Green17
