module
public import Green17.CanonicalWickTensor

public section
open MeasureTheory
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct

variable {ι J : Type*} {d e q : ℕ} [Fintype J]

@[expose] def wickFreshDegrees (d : ℕ) (D : J → ℕ) : Unit ⊕ J → ℕ :=
  Sum.elim (fun _ => d) D

@[expose] def wickFreshArrays (A : (Fin d → ι) → ℝ) (D : J → ℕ)
    (B : ∀ j, (Fin (D j) → ι) → ℝ) :
    (j : Unit ⊕ J) → (Fin (wickFreshDegrees d D j) → ι) → ℝ
  | .inl _ => A
  | .inr j => B j

@[expose] noncomputable def wickFreshEnumeration (tag : Fin e → J) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j}) :
    (j : Unit ⊕ J) → Fin (wickFreshDegrees d D j) ≃
      {x : Fin (d+e) // freshTag tag x = j}
  | .inl () => freshFiber tag
  | .inr j => (enum j).trans (retainedFiber tag j)

theorem wickFreshFactors_eq (tag : Fin e → J) (A : (Fin d → ι) → ℝ) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j}) (B : ∀ j, (Fin (D j) → ι) → ℝ) :
    freshFactors tag A (fun j z => B j (z ∘ enum j)) =
      fun j z => wickFreshArrays A D B j (z ∘ wickFreshEnumeration tag D enum j) := by
  funext j z
  rcases j with ⟨⟩ | j
  · rfl
  · rfl

theorem chaosL2_append_eq_canonicalFresh [Fintype ι] [DecidableEq ι]
    (tag : Fin e → J) (A : (Fin d → ι) → ℝ) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j}) (B : ∀ j, (Fin (D j) → ι) → ℝ) :
    chaosL2 (appendTensor A (literalTensorOfArrays tag D enum B)) =
      canonicalWickL2 (wickFreshDegrees d D) (wickFreshArrays A D B) := by
  unfold literalTensorOfArrays
  rw [appendTensor_eq_labeledFresh, wickFreshFactors_eq]
  exact chaosL2_literalTensor_eq_canonical (freshTag tag) (wickFreshDegrees d D)
    (wickFreshEnumeration tag D enum) (wickFreshArrays A D B)

variable [DecidableEq J]

@[expose] noncomputable def wickResidualEnumeration (tag : Fin (q+d) → J)
    (D : J → ℕ) (enum : ∀ j, Fin (D j) ≃ {x // tag x = j}) (j : EqualGrade tag)
    (k : {k // k ≠ j.val}) : Fin (D k.val) ≃ {v // residualTag tag j v = k} :=
  (enum k.val).trans (residualFiber tag j k)

theorem chaosL2_free_eq_canonicalResidual [Fintype ι] [DecidableEq ι]
    (tag : Fin (q+d) → J) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (B : ∀ j, (Fin (D j) → ι) → ℝ) (j : EqualGrade tag) :
    chaosL2 (freeFactor tag (fun k z => B k (z ∘ enum k)) j) =
      canonicalWickL2 (fun k : {k // k ≠ j.val} => D k.val)
        (fun k => B k.val) := by
  have hf : freeFactor tag (fun k z => B k (z ∘ enum k)) j =
      literalTensorOfArrays (residualTag tag j) (fun k => D k.val)
        (wickResidualEnumeration tag D enum j) (fun k => B k.val) := by
    funext v
    rw [freeFactor_eq_labeledResidual]
    rfl
  rw [hf, chaosL2_literalTensor_eq_canonical]

theorem oldDegree_eq_matched (tag : Fin (q+d) → J) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j}) (j : EqualGrade tag) :
    D j.val = d := by
  simpa only [Fintype.card_fin, j.property] using Fintype.card_congr (enum j.val)

theorem norm_canonicalWickL2_le [Fintype ι] [DecidableEq ι] (D : J → ℕ)
    (A : ∀ j, (Fin (D j) → ι) → ℝ) (C : J → ℝ)
    (hC : ∀ j, wordNorm (A j) ≤ C j) :
    ‖canonicalWickL2 D A‖ ≤ Real.sqrt ((WickTotalSlots D).factorial : ℝ) * ∏ j, C j := by
  apply (norm_chaosL2_le _).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  change arrayNorm (literalTensorOfArrays (canonicalWickTag D) D (canonicalWickFiber D) A) ≤ _
  unfold literalTensorOfArrays
  rw [arrayNorm_labeledTensor]
  apply Finset.prod_le_prod₀
  · exact fun j _ => Real.sqrt_nonneg _
  · intro j _
    rw [arrayNorm_relabel (canonicalWickFiber D j)]
    exact hC j

#print axioms norm_canonicalWickL2_le
#print axioms chaosL2_append_eq_canonicalFresh
#print axioms chaosL2_free_eq_canonicalResidual
end Green17.SymmetricChaos
