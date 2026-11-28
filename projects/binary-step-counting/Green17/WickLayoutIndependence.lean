module
public import Green17.WickFreshLabel
public import Green17.ChaosL2Linear

public section
open WithLp MeasureTheory
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {J : Type*} {ι : Type*} {N M : ℕ}

theorem chaos_slotPermutation [Fintype ι] [DecidableEq ι]
    (T : (Fin N → ι) → ℝ) (σ : Equiv.Perm (Fin N)) (x : ι → ℝ) :
    chaos (fun z => T (z ∘ σ)) x = chaos T x := by
  unfold chaos
  calc
    _ = ∑ u, T (u ∘ σ) * HermiteProduct.raw (multiplicity (u ∘ σ)) x := by
      apply Finset.sum_congr rfl
      intro u _
      rw [multiplicity_comp]
    _ = _ := sum_wordPerm (fun u => T u * HermiteProduct.raw (multiplicity u) x) σ

theorem chaosL2_slotPermutation [Fintype ι] [DecidableEq ι]
    (T : (Fin N → ι) → ℝ) (σ : Equiv.Perm (Fin N)) :
    chaosL2 (fun z => T (z ∘ σ)) = chaosL2 T := by
  apply Lp.ext
  filter_upwards [chaosL2_coefficients_ae (fun z => T (z ∘ σ)), chaosL2_coefficients_ae T]
    with x h₁ h₂
  rw [h₁,h₂,chaos_slotPermutation]

theorem ofFiberEquiv_on_fiber {X Y J : Type*} {tag : X → J} {tag' : Y → J}
    (h : ∀ j, {x // tag x = j} ≃ {y // tag' y = j}) (j : J)
    (x : {x // tag x = j}) :
    Equiv.ofFiberEquiv h x.val = (h j x).val := by
  rcases x with ⟨x,hx⟩
  subst j
  rfl

@[expose] def literalTensorOfArrays [Fintype J]
    (tag : Fin N → J) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (A : ∀ j, (Fin (D j) → ι) → ℝ) :
    (Fin N → ι) → ℝ :=
  labeledTensor tag (fun j z => A j (z ∘ enum j))

theorem literalTensorOfArrays_reindex [Fintype J]
    (tag : Fin N → J) (tag' : Fin M → J) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (enum' : ∀ j, Fin (D j) ≃ {x // tag' x = j})
    (A : ∀ j, (Fin (D j) → ι) → ℝ) (z : Fin M → ι) :
    literalTensorOfArrays tag D enum A
      (z ∘ Equiv.ofFiberEquiv (fun j => (enum j).symm.trans (enum' j))) =
    literalTensorOfArrays tag' D enum' A z := by
  unfold literalTensorOfArrays labeledTensor
  apply Finset.prod_congr rfl
  intro j _
  apply congrArg (A j)
  funext k
  change z (Equiv.ofFiberEquiv (fun j => (enum j).symm.trans (enum' j)) (enum j k).val) =
    z (enum' j k).val
  rw [ofFiberEquiv_on_fiber (fun j => (enum j).symm.trans (enum' j)) j (enum j k)]
  simp

/-- The Gaussian polynomial represented by a labeled tensor depends only on
the family of primitive blocks, not on slot order or enumeration. -/
theorem chaosL2_literalTensor_layout [Fintype J] [Fintype ι] [DecidableEq ι]
    (tag : Fin N → J) (tag' : Fin M → J) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (enum' : ∀ j, Fin (D j) ≃ {x // tag' x = j})
    (A : ∀ j, (Fin (D j) → ι) → ℝ) :
    chaosL2 (literalTensorOfArrays tag D enum A) = chaosL2 (literalTensorOfArrays tag' D enum' A) := by
  let e := Equiv.ofFiberEquiv (fun j => (enum j).symm.trans (enum' j))
  have hn : N=M := by simpa using (Fintype.card_congr e)
  subst M
  have h : (fun z => literalTensorOfArrays tag D enum A (z ∘ e)) =
      literalTensorOfArrays tag' D enum' A := by
    funext z
    exact literalTensorOfArrays_reindex tag tag' D enum enum' A z
  rw [← h, chaosL2_slotPermutation]

#print axioms chaosL2_literalTensor_layout
end Green17.SymmetricChaos
