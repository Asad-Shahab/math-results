module
public import Green17.GaussianCoordinateRelabel
public import Green17.SharedRoleCompletion

public section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace Green17.SymmetricChaos

variable (ν : ProbabilityMeasure (ℕ → ℝ)) (K : ℕ → ℕ → ℝ) (hν : HasGaussianCoordinateLaws ν K)
variable {J : Type*} (j₀ : J) (r : J → ℕ → ℕ)
variable (hK : ∀ j a b, K (r j a) (r j b) = K (r j₀ a) (r j₀ b))

noncomputable abbrev sharedRoleMarginal : Measure (ℕ → ℝ) :=
  (ν.map (coordinateRelabel (r j₀)) : Measure (ℕ → ℝ))

include hν hK in
theorem roleRelabel_measurePreserving (j : J) :
    MeasurePreserving (coordinateRelabel (r j)) (ν : Measure (ℕ → ℝ)) (sharedRoleMarginal ν j₀ r) := by
  refine ⟨measurable_coordinateRelabel (r j),?_⟩
  exact congrArg ProbabilityMeasure.toMeasure (gaussianCoordinateLaws_relabel_same ν K hν _ _ (hK j))

/-- All roles use one L² feature on the common Gaussian marginal when their
finite approximating formulas are shared. Equal covariance is required for
the entire role label catalogue; equality on each finite restriction is enough. -/
theorem exists_gaussian_sharedRole_completion
    (p : ℕ → ((ℕ → ℝ) →₂[sharedRoleMarginal ν j₀ r] ℝ))
    (q : J → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ))
    (h : ∀ j, Tendsto (fun n => Lp.compMeasurePreserving (coordinateRelabel (r j))
      (roleRelabel_measurePreserving ν K hν j₀ r hK j) (p n)) atTop (𝓝 (q j))) :
    ∃ P : (ℕ → ℝ) →₂[sharedRoleMarginal ν j₀ r] ℝ, Tendsto p atTop (𝓝 P) ∧
      ∀ j, q j = Lp.compMeasurePreserving (coordinateRelabel (r j))
        (roleRelabel_measurePreserving ν K hν j₀ r hK j) P :=
  exists_shared_role_L2_completion j₀ (fun j => coordinateRelabel (r j))
    (roleRelabel_measurePreserving ν K hν j₀ r hK) p q h

#print axioms exists_gaussian_sharedRole_completion
end Green17.SymmetricChaos
