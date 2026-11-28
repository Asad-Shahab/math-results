module
public import Green17.CanonicalWickOperations
public import Green17.PrimitiveWickShorter

public section
open Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos

variable {I J : Type*} [Fintype J] [DecidableEq J]
variable (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

@[expose] def transportGradeFamilies {d e : ℕ} (h : d=e)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d)) :
    HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) e) :=
  h ▸ A

theorem transportGradeFamilies_value {d e : ℕ} (h : d=e)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d)) (i : I) :
    ((transportGradeFamilies ιs h A).val i).val.ofLp =
      transportArray h (A.val i).val.ofLp := by
  subst e
  rfl

@[expose] noncomputable def primitiveCovarianceEval {d e : ℕ} (h : e=d)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (B : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) e)) (i : I) : ℝ :=
  (d.factorial : ℝ) * ∑ w, (A.val i).val.ofLp w * (transportArray h (B.val i).val.ofLp) w

@[expose] noncomputable def primitiveCovarianceLimit (U : Ultrafilter I) {d e : ℕ} (h : e=d)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (B : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) e)) : ℝ :=
  (d.factorial : ℝ) * ⟪HilbertUltra.familyClass _ U A,
    HilbertUltra.familyClass _ U (transportGradeFamilies ιs h B)⟫_ℝ

theorem primitiveCovarianceEval_tendsto (U : Ultrafilter I) {d e : ℕ} (h : e=d)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (B : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) e)) :
    Tendsto (primitiveCovarianceEval ιs h A B) (U : Filter I)
      (𝓝 (primitiveCovarianceLimit ιs U h A B)) := by
  subst e
  exact tendsto_primitiveCovariance ιs U A B

/-- One primitive multiplies a product indexed by old labels. Its output
consists of fresh insertion plus canonical residuals weighted by the genuine
covariances of the equal-degree matched labels. -/
theorem canonical_primitive_wick_step
    (U : Ultrafilter I) {q d : ℕ} (hd : 0 < d)
    (tag : Fin (q+d) → J) (D : J → ℕ) (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (hA : HilbertUltra.familyClass _ U A ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U d))ᗮ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ) :
    let a := fun i => (A.val i).val.ofLp
    let b := fun i j => ((B j).val i).val.ofLp
    Tendsto (fun i =>
      ‖(∑ r : Fin (min d (q+d)+1), productTermL2 (a i)
          (symmetrize (literalTensorOfArrays tag D enum (b i))) r) -
        (canonicalWickL2 (wickFreshDegrees d D) (wickFreshArrays (a i) D (b i)) +
          ∑ j : EqualGrade tag, primitiveCovarianceEval ιs (oldDegree_eq_matched tag D enum j)
            A (B j.val) i • canonicalWickL2 (fun k : {k // k ≠ j.val} => D k.val)
              (fun k => b i k.val))‖) (U : Filter I) (𝓝 0) := by
  dsimp only
  have h := primitive_wick_step ιs U hd tag D enum A hA B hB
  convert h using 1
  funext i
  have hf : (fun j z => ((B j).val i).val.ofLp (z ∘ enum j)) =
      literalPrimitiveFactor ιs tag D enum B i := rfl
  rw [← chaosL2_append_eq_canonicalFresh tag _ D enum]
  have hwhole :
      wholeContributionL2 (A.val i).val.ofLp
        (freeFactor tag (literalPrimitiveFactor ιs tag D enum B i))
        (matchedFactor tag (literalPrimitiveFactor ιs tag D enum B i)) =
      ∑ j : EqualGrade tag, primitiveCovarianceEval ιs (oldDegree_eq_matched tag D enum j)
        A (B j.val) i • canonicalWickL2 (fun k : {k // k ≠ j.val} => D k.val)
          (fun k => ((B k.val).val i).val.ofLp) := by
    unfold wholeContributionL2
    apply Finset.sum_congr rfl
    intro j _
    rw [matchedFactor_literalPrimitive ιs tag D enum B i j (oldDegree_eq_matched tag D enum j)]
    rw [← hf, chaosL2_free_eq_canonicalResidual tag D enum]
    rfl
  rw [hwhole]
  rfl

#print axioms canonical_primitive_wick_step
#print axioms primitiveCovarianceEval_tendsto
end Green17.SymmetricChaos
