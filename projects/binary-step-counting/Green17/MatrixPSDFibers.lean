module
public import Green17.MatrixPSDEntryLimit

public section
open Matrix
open scoped BigOperators MatrixOrder
namespace Green17.SymmetricChaos
variable {J K : Type*} [Fintype J] [Fintype K]

/-- A matrix vanishing between distinct fibers is positive semidefinite if
each of its fiber blocks is. This allows grade-dependent covariance floors. -/
theorem matrix_posSemidef_of_fiberBlocks (w : J → K) (M : Matrix J J ℝ)
    (hz : ∀ a b, w a ≠ w b → M a b = 0)
    (h : ∀ k, (M.submatrix (fun a : {x // w x = k} => a.val)
      (fun a : {x // w x = k} => a.val)).PosSemidef) :
    M.PosSemidef := by
  classical
  let e := Equiv.sigmaFiberEquiv w
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext a b
    rw [Matrix.conjTranspose_apply,star_trivial]
    by_cases he : w a = w b
    · exact congrArg (fun N : Matrix {x // w x = w b} {x // w x = w b} ℝ =>
        N ⟨a,he⟩ ⟨b,rfl⟩) (h (w b)).isHermitian
    · rw [hz b a (Ne.symm he),hz a b he]
  · intro x
    simp only [star_trivial,Matrix.mulVec,dotProduct,Finset.mul_sum]
    have ha (a : J) : (∑ b, x a * (M a b * x b)) =
        ∑ b : {b // w b = w a}, x a * (M a b.val * x b.val) := by
      have hh := Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset J))
        (p := fun b => w b = w a) (fun b => x a * (M a b * x b))
      rw [Finset.subtype_univ, Finset.sum_filter] at hh
      rw [hh]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      by_cases he : w b = w a
      · rw [if_pos he]
      · rw [if_neg he,hz a b (Ne.symm he),zero_mul,mul_zero]
    calc
      _ = ∑ a, ∑ b : {b // w b = w a}, x a * (M a b.val * x b.val) := Finset.sum_congr rfl (fun a _ => ha a)
      _ = ∑ a : Σ k, {b // w b = k}, ∑ b : {b // w b = a.1}, x a.2.val * (M a.2.val b.val * x b.val) := by
        apply Fintype.sum_equiv e.symm
        intro a
        rfl
      _ = ∑ k, ∑ a : {b // w b = k}, ∑ b : {b // w b = k}, x a.val * (M a.val b.val * x b.val) :=
        Fintype.sum_sigma _
      _ ≥ 0 := by
        apply Finset.sum_nonneg
        intro k _
        have hh := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (h k)).2
          (fun a : {b // w b = k} => x a.val)
        simpa only [star_trivial,Matrix.mulVec,dotProduct,Finset.mul_sum,Matrix.submatrix_apply] using hh

#print axioms matrix_posSemidef_of_fiberBlocks
end Green17.SymmetricChaos
