module
public import Green17.WickLayoutIndependence

public section
open MeasureTheory
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct

variable {J ι : Type*} [Fintype J]

abbrev WickTotalSlots (D : J → ℕ) := Fintype.card (Σ j, Fin (D j))

@[expose] noncomputable def canonicalWickTag (D : J → ℕ) (i : Fin (WickTotalSlots D)) : J :=
  ((Fintype.equivFin (Σ j, Fin (D j))).symm i).fst

@[expose] noncomputable def canonicalWickFiber (D : J → ℕ) (j : J) :
    Fin (D j) ≃ {i // canonicalWickTag D i = j} :=
  let e := Fintype.equivFin (Σ j, Fin (D j))
  Equiv.ofBijective (fun k => ⟨e ⟨j,k⟩, by
    change (e.symm (e ⟨j,k⟩)).fst = j
    rw [e.symm_apply_apply]⟩)
    ⟨by
      intro a b h
      have hs := e.injective (congrArg Subtype.val h)
      exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2, by
      intro x
      obtain ⟨⟨j',k⟩,hk⟩ := e.surjective x.val
      have hs : j' = j := by
        have ht := x.property
        change (e.symm x.val).fst = j at ht
        rwa [← hk, e.symm_apply_apply] at ht
      subst j'
      exact ⟨k, Subtype.ext hk⟩⟩

@[expose] noncomputable def canonicalWickArray (D : J → ℕ)
    (A : ∀ j, (Fin (D j) → ι) → ℝ) : (Fin (WickTotalSlots D) → ι) → ℝ :=
  literalTensorOfArrays (canonicalWickTag D) D (canonicalWickFiber D) A

variable [Fintype ι] [DecidableEq ι]

@[expose] noncomputable def canonicalWickL2 (D : J → ℕ)
    (A : ∀ j, (Fin (D j) → ι) → ℝ) : (ι → ℝ) →₂[std ι] ℝ :=
  chaosL2 (canonicalWickArray D A)

theorem chaosL2_literalTensor_eq_canonical {N : ℕ} (tag : Fin N → J) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (A : ∀ j, (Fin (D j) → ι) → ℝ) :
    chaosL2 (literalTensorOfArrays tag D enum A) = canonicalWickL2 D A :=
  chaosL2_literalTensor_layout tag (canonicalWickTag D) D enum (canonicalWickFiber D) A

theorem canonicalWickL2_mean_nonempty (D : J → ℕ) (A : ∀ j, (Fin (D j) → ι) → ℝ)
    (hpos : ∃ j, 0 < D j) :
    (∫ x, (canonicalWickL2 D A : (ι → ℝ) → ℝ) x ∂std ι) = 0 := by
  obtain ⟨j,hj⟩ := hpos
  have hd : 0 < WickTotalSlots D := Fintype.card_pos_iff.mpr ⟨⟨j,⟨0,hj⟩⟩⟩
  exact (integral_congr_ae (chaosL2_coefficients_ae _)).trans
    (integral_chaos_posDegree_zero hd _)

#print axioms chaosL2_literalTensor_eq_canonical
end Green17.SymmetricChaos
