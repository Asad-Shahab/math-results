module
public import Green17.CanonicalWickTensor

public section
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {J K ι : Type*} [Fintype J] [Fintype K] [Fintype ι] [DecidableEq ι]

/-- Relabeling primitive occurrences retains the same physical Wick polynomial. -/
theorem canonicalWickL2_equiv (e : J ≃ K) (D : J → ℕ)
    (A : ∀ j, (Fin (D j) → ι) → ℝ) :
    canonicalWickL2 D A = canonicalWickL2 (fun k => D (e.symm k)) (fun k => A (e.symm k)) := by
  let tag := canonicalWickTag D
  let t : Fin (WickTotalSlots D) → K := fun x => e (tag x)
  let f (k : K) : {x // tag x = e.symm k} ≃ {x // t x = k} :=
    (Equiv.refl _).subtypeEquiv (fun x => by
      change tag x = e.symm k ↔ e (tag x) = k
      exact ⟨fun h => by rw [h,e.apply_symm_apply], fun h => e.injective (h.trans (e.apply_symm_apply k).symm)⟩)
  let enum (k : K) : Fin (D (e.symm k)) ≃ {x // t x=k} :=
    (canonicalWickFiber D (e.symm k)).trans (f k)
  have h : canonicalWickArray D A =
      literalTensorOfArrays t (fun k => D (e.symm k)) enum (fun k => A (e.symm k)) := by
    funext z
    unfold canonicalWickArray literalTensorOfArrays labeledTensor
    apply Fintype.prod_equiv e
    intro j
    have hk : e.symm (e j) = j := e.symm_apply_apply j
    change A j (fun p => z (canonicalWickFiber D j p).val) =
      A (e.symm (e j)) (fun p => z (canonicalWickFiber D (e.symm (e j)) p).val)
    rw [hk]
  unfold canonicalWickL2 at ⊢
  rw [h]
  exact chaosL2_literalTensor_eq_canonical t _ enum _

#print axioms canonicalWickL2_equiv
end Green17.SymmetricChaos
