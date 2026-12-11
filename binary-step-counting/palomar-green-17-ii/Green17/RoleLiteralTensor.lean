module
public import Green17.RolePrimitiveTransport
public import Green17.CanonicalWickTensor

public section
open Matrix
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {A B J : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype J]

@[expose] def layoutSlotEquiv {d : ℕ} (tag : Fin d → J) (D : J → ℕ)
    (e : ∀ j, Fin (D j) ≃ {x // tag x = j}) : (Σ j, Fin (D j)) ≃ Fin d :=
  (Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv tag)

@[expose] def layoutWordEquiv {d : ℕ} (tag : Fin d → J) (D : J → ℕ)
    (e : ∀ j, Fin (D j) ≃ {x // tag x = j}) : (Fin d → A) ≃ ((j : J) → Fin (D j) → A) :=
  { toFun := fun w j k => w (e j k).val
    invFun := fun b t => let s := (layoutSlotEquiv tag D e).symm t; b s.1 s.2
    left_inv := fun w => by
      funext t
      let z := (layoutSlotEquiv tag D e).symm t
      change w (layoutSlotEquiv tag D e z) = w t
      rw [Equiv.apply_symm_apply]
    right_inv := fun b => by
      funext j k
      have he : (layoutSlotEquiv tag D e).symm (e j k).val = ⟨j,k⟩ :=
        (layoutSlotEquiv tag D e).symm_apply_apply ⟨j,k⟩
      exact congrArg (fun t : Σ j, Fin (D j) => b t.1 t.2) he }

theorem wordTensor_mulVec_literal {d : ℕ} (M : Matrix B A ℝ) (tag : Fin d → J)
    (D : J → ℕ) (e : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (X : ∀ j, (Fin (D j) → A) → ℝ) :
    wordTensor M d *ᵥ literalTensorOfArrays tag D e X =
      literalTensorOfArrays tag D e (fun j => wordTensor M (D j) *ᵥ X j) := by
  classical
  funext u
  change (∑ v, wordTensor M d u v * literalTensorOfArrays tag D e X v) = _
  unfold literalTensorOfArrays labeledTensor
  change (∑ v, wordTensor M d u v * ∏ j, X j (fun k => v (e j k).val)) =
    ∏ j, ∑ w : Fin (D j) → A, wordTensor M (D j) (fun k => u (e j k).val) w * X j w
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (layoutWordEquiv tag D e)
  intro v
  have ht : wordTensor M d u v = ∏ j, wordTensor M (D j)
      (fun k => u (e j k).val) (fun k => v (e j k).val) := by
    unfold wordTensor
    rw [← Fintype.prod_sigma (fun z : Σ j, Fin (D j) => M (u (e z.1 z.2).val) (v (e z.1 z.2).val))]
    exact Fintype.prod_equiv (layoutSlotEquiv tag D e).symm _ _ (fun t => by
      let z := (layoutSlotEquiv tag D e).symm t
      change M (u t) (v t) = M (u (layoutSlotEquiv tag D e z)) (v (layoutSlotEquiv tag D e z))
      rw [Equiv.apply_symm_apply])
  rw [ht,← Finset.prod_mul_distrib]
  rfl

/-- Role transport commutes with collecting the primitive occurrences of a
canonical Wick array, prior to evaluating it. -/
theorem wordTensor_mulVec_canonicalWickArray (M : Matrix B A ℝ) (D : J → ℕ)
    (X : ∀ j, (Fin (D j) → A) → ℝ) :
    wordTensor M (WickTotalSlots D) *ᵥ canonicalWickArray D X =
      canonicalWickArray D (fun j => wordTensor M (D j) *ᵥ X j) :=
  wordTensor_mulVec_literal M _ _ _ _

#print axioms wordTensor_mulVec_canonicalWickArray
end Green17.SymmetricChaos
