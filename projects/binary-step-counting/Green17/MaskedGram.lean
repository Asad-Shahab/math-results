module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.Ring

public section
open Matrix
open scoped BigOperators MatrixOrder
namespace Green17.SymmetricChaos

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Restrict a real matrix to selected rows, retaining the index type. -/
@[expose] def maskRows (p : A → Bool) (M : Matrix A B ℝ) : Matrix A B ℝ :=
  fun i j => if p i then M i j else 0

theorem gram_eq_mask_add_complement (p : A → Bool) (M : Matrix A B ℝ) :
    Mᵀ * M = (maskRows p M)ᵀ * maskRows p M +
      (maskRows (fun i => !p i) M)ᵀ * maskRows (fun i => !p i) M := by
  ext x y
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : p i <;> simp [maskRows,h]

/-- Removing a common contribution supported on a set of orthogonal atom
rows leaves a positive semidefinite residual. -/
theorem gram_sub_maskGram_posSemidef (p : A → Bool) (M : Matrix A B ℝ) :
    (Mᵀ * M - (maskRows p M)ᵀ * maskRows p M).PosSemidef := by
  rw [gram_eq_mask_add_complement p M,add_sub_cancel_left]
  let N := maskRows (fun i => !p i) M
  change (Nᵀ * N).PosSemidef
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self N

#print axioms gram_sub_maskGram_posSemidef
end Green17.SymmetricChaos
