module
public import Green17.GaussianCoordinateL2
public import Green17.TernaryRoleSameMarginal

public section
open scoped BigOperators InnerProductSpace
namespace Green17.SymmetricChaos

variable {J E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A finite linear combination in an L² catalogue has exactly the norm of
the corresponding combination of Hilbert representatives with the same Gram. -/
theorem finiteLinearCombination_norm_eq (x : J → E) (y : J → F)
    (h : ∀ i j, ⟪x i,x j⟫_ℝ = ⟪y i,y j⟫_ℝ) (s : Finset J) (b : J → ℝ) :
    ‖∑ j ∈ s, b j • x j‖ = ‖∑ j ∈ s, b j • y j‖ := by
  have he :
      ⟪∑ j ∈ s, b j • x j,∑ j ∈ s, b j • x j⟫_ℝ =
        ⟪∑ j ∈ s, b j • y j,∑ j ∈ s, b j • y j⟫_ℝ := by
    simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,h]
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  nlinarith [norm_nonneg (∑ j ∈ s, b j • x j),norm_nonneg (∑ j ∈ s, b j • y j)]

#print axioms finiteLinearCombination_norm_eq
end Green17.SymmetricChaos
