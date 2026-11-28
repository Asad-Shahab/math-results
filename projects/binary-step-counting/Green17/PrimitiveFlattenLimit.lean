module
public import Green17.PrimitiveFlattenPairing
public import Green17.HilbertOperatorVanishing
public import Green17.ChaosMultiplicationBound

/-! The ultralimit primitive pairing criterion forces every proper
flattening to vanish in the actual Euclidean operator norm. -/
public section
open Filter Matrix WithLp
open scoped Topology Matrix.Norms.L2Operator RealInnerProductSpace
namespace Green17.SymmetricChaos

theorem tendsto_flatten_zero_of_tensorPairings {I : Type*} (U : Ultrafilter I)
    {ι : I → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] {p q : ℕ}
    (A : ∀ i, (Fin (p+q) → ι i) → ℝ) (hA : ∀ i, Symmetric (A i))
    (C : ℝ) (hC : ∀ i, wordNorm (A i) ≤ C)
    (h : ∀ (X : HilbertUltra.boundedFamilies (fun i => EuclideanSpace ℝ (Fin p → ι i)))
      (Y : HilbertUltra.boundedFamilies (fun i => EuclideanSpace ℝ (Fin q → ι i))),
      Tendsto (fun i => wordPairing (A i)
        (symmetrize (appendTensor (X.val i).ofLp (Y.val i).ofLp)))
        (U : Filter I) (𝓝 0)) :
    Tendsto (fun i => ‖flatten (A i)‖) (U : Filter I) (𝓝 0) := by
  let E := fun i => EuclideanSpace ℝ (Fin q → ι i)
  let F := fun i => EuclideanSpace ℝ (Fin p → ι i)
  let T (i : I) : E i →L[ℝ] F i := (Matrix.toEuclideanLin (𝕜 := ℝ) (flatten (A i))).toContinuousLinearMap
  change Tendsto (fun i => ‖T i‖) (U : Filter I) (𝓝 0)
  apply HilbertUltra.tendsto_opNorm_zero_of_pairings E F U T C
  · intro i
    change ‖flatten (A i)‖ ≤ C
    exact (Flattening.opNorm_le_hsNorm _).trans (hsNorm_flatten (A i) ▸ hC i)
  · intro X Y
    convert h Y X using 1
    funext i
    rw [wordPairing_symmetrize_right (hA i),wordPairing_appendTensor_eq_inner,real_inner_comm]
    rfl

#print axioms tendsto_flatten_zero_of_tensorPairings
end Green17.SymmetricChaos
