module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.Algebra.Monoid

public section
open Matrix Filter
open scoped BigOperators Topology MatrixOrder
namespace Green17.SymmetricChaos

variable {I J : Type*} [Fintype J]

/-- A finite covariance floor passes to the same limit as all of its entries. -/
theorem matrix_posSemidef_of_entry_tendsto {L : Filter I} [L.NeBot]
    (M : I → Matrix J J ℝ) (G : Matrix J J ℝ)
    (hM : ∀ᶠ i in L, (M i).PosSemidef)
    (h : ∀ a b, Tendsto (fun i => M i a b) L (𝓝 (G a b))) : G.PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext a b
    change star (G b a) = G a b
    rw [star_trivial]
    have he : (fun i => M i a b) =ᶠ[L] (fun i => M i b a) := by
      filter_upwards [hM] with i hi
      have hh := congrArg (fun A : Matrix J J ℝ => A a b) hi.isHermitian
      simpa only [Matrix.conjTranspose_apply,star_trivial] using hh.symm
    exact tendsto_nhds_unique (h b a) ((h a b).congr' he)
  · intro x
    have ha : Tendsto (fun i => ∑ a, ∑ b, x a * (M i a b * x b)) L
        (𝓝 (∑ a, ∑ b, x a * (G a b * x b))) :=
      tendsto_finsetSum _ (fun a _ => tendsto_finsetSum _ (fun b _ =>
        ((h a b).mul_const (x b)).const_mul (x a)))
    have hb : ∀ᶠ i in L, 0 ≤ ∑ a, ∑ b, x a * (M i a b * x b) := by
      filter_upwards [hM] with i hi
      simpa only [star_trivial,Matrix.mulVec,dotProduct,Finset.mul_sum] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hi).2 x
    simpa only [star_trivial,Matrix.mulVec,dotProduct,Finset.mul_sum] using ge_of_tendsto ha hb

#print axioms matrix_posSemidef_of_entry_tendsto
end Green17.SymmetricChaos
