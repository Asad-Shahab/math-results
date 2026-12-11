module
public import Green17.OldBlockPrimitiveCut
public import Green17.ArbitraryLabeledWickStep

public section
open Filter WithLp
open scoped BigOperators Topology Matrix.Norms.L2Operator InnerProductSpace
namespace Green17.SymmetricChaos

theorem primitive_tendsto_transport_flatten
    {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
    (U : Ultrafilter I) {d p r : ℕ} (hs : d = p+r) (hp : 0 < p) (hr : 0 < r)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (hA : HilbertUltra.familyClass _ U A ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U d))ᗮ) :
    Tendsto (fun i => ‖flatten (transportArray hs (A.val i).val.ofLp)‖)
      (U : Filter I) (𝓝 0) := by
  subst d
  exact primitive_grade_tendsto_flatten_zero ιs U hp hr A hA

@[expose] def literalPrimitiveFactor
    {I J : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] {N : ℕ}
    (tag : Fin N → J) (D : J → ℕ) (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (i : I) (j : J) (z : {x // tag x = j} → ιs i) : ℝ :=
  ((B j).val i).val.ofLp (z ∘ enum j)

/-- Actual primitive families in the graded Hilbert limit satisfy the full
one-step labeled Gaussian Wick recurrence, with no smallness assumptions left. -/
theorem primitive_wick_step
    {I J : Type*} [Fintype J] [DecidableEq J]
    (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
    (U : Ultrafilter I) {q d : ℕ} (hd : 0 < d)
    (tag : Fin (q+d) → J) (D : J → ℕ) (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (hA : HilbertUltra.familyClass _ U A ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U d))ᗮ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ) :
    let F := literalPrimitiveFactor ιs tag D enum B
    let a := fun i => (A.val i).val.ofLp
    Tendsto (fun i => ‖(∑ r, productTermL2 (a i) (symmetrize (labeledTensor tag (F i))) r) -
      (chaosL2 (appendTensor (a i) (labeledTensor tag (F i))) +
        wholeContributionL2 (a i) (freeFactor tag (F i)) (matchedFactor tag (F i)))‖)
      (U : Filter I) (𝓝 0) := by
  classical
  dsimp only
  obtain ⟨M,hM⟩ := A.property
  choose N hN using (fun j => (B j).property)
  refine tendsto_primitive_mul_literal_labeled hd tag (literalPrimitiveFactor ιs tag D enum B)
    (fun i => (A.val i).property) (CA := max M 0) (le_max_right _ _)
    (fun j => max (N j) 0) (fun j => le_max_right _ _) ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun i => by
      rw [wordNorm_eq_toLp_norm]
      exact (hM i).trans (le_max_left _ _)
  · exact Filter.Eventually.of_forall fun i j => by
      unfold literalPrimitiveFactor
      rw [arrayNorm_relabel (enum j)]
      change wordNorm ((B j).val i).val.ofLp ≤ _
      rw [wordNorm_eq_toLp_norm]
      exact (hN j i).trans (le_max_left _ _)
  · intro r hr hrd
    exact primitive_tendsto_transport_flatten ιs U (leftSize r) (by omega) hr A hA
  · intro σ j ho hi
    let e := (enum j).trans (permutedFiber tag σ j)
    exact primitive_tendsto_leftBlock ιs U (fun x => permutedTag tag σ x = j)
      ho hi e (B j) (hB j)
  · intro σ j ho hi
    exact primitive_tendsto_middleBlock ιs U (fun x => permutedTag tag σ x = j) ho hi A hA

#print axioms primitive_wick_step
end Green17.SymmetricChaos
