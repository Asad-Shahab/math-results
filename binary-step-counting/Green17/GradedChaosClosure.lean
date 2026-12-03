module
public import Green17.ChaosL2Linear
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public section
open MeasureTheory
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[expose] noncomputable def gradedCollectArray {J : Type*} [Fintype J] {D : ℕ}
    (g : J → ℕ) (A : ∀ j, (Fin (g j) → ι) → ℝ) (k : Fin D) :
    (Fin k.val → ι) → ℝ :=
  ∑ j, if h : g j = k.val then transportArray h (symmetrize (A j)) else 0

theorem symmetric_gradedCollectArray {J : Type*} [Fintype J] {D : ℕ}
    (g : J → ℕ) (A : ∀ j, (Fin (g j) → ι) → ℝ) (k : Fin D) :
    Symmetric (gradedCollectArray g A k) := by
  intro u σ
  unfold gradedCollectArray
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : g j = k.val
  · rw [dite_eq_left h]
    exact (symmetric_transport h (symmetric_symmetrize (A j))) u σ
  · simp [h]

theorem gradedCollectArray_eval {J : Type*} [Fintype J] {D : ℕ}
    (g : J → ℕ) (A : ∀ j, (Fin (g j) → ι) → ℝ) (hg : ∀ j, g j < D) :
    gradedChaos (gradedCollectArray (D := D) g A) = ∑ j, chaosL2 (A j) := by
  classical
  unfold gradedChaos gradedCollectArray
  simp_rw [chaosL2_sum_arrays]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (⟨g j,hg j⟩ : Fin D)]
  · rw [dite_eq_left rfl, chaosL2_transport_array, chaosL2_symmetrize]
  · intro k _ hk
    have h : g j ≠ k.val := fun hh => hk (Fin.ext hh.symm)
    rw [dite_eq_right h, chaosL2_zero_array]
  · simp

abbrev WickProductLabel (D E : ℕ) :=
  Σ i : Fin D, Σ j : Fin E, Fin (min i.val j.val + 1)

@[expose] def wickProductGrade {D E : ℕ} (x : WickProductLabel D E) : ℕ :=
  (x.1.val - x.2.2.val) + (x.2.1.val - x.2.2.val)

theorem wickProductGrade_lt {D E : ℕ} (x : WickProductLabel D E) :
    wickProductGrade x < D+E := by
  unfold wickProductGrade
  have h₁ := x.1.isLt
  have h₂ := x.2.1.isLt
  omega

@[expose] noncomputable def wickProductArray {D E : ℕ}
    (A : (i : Fin D) → (Fin i.val → ι) → ℝ)
    (B : (j : Fin E) → (Fin j.val → ι) → ℝ) (x : WickProductLabel D E) :
    (Fin (wickProductGrade x) → ι) → ℝ :=
  slotFactor (x.1.val - x.2.2.val) (x.2.1.val - x.2.2.val) x.2.2.val •
    contract (transportArray (leftSize x.2.2) (A x.1))
      (transportArray (rightSize x.2.2) (B x.2.1))

/-- Exact bounded-degree coefficients of the product of two finite chaos sums. -/
@[expose] noncomputable def gradedMultiplyArrays {D E : ℕ}
    (A : (i : Fin D) → (Fin i.val → ι) → ℝ)
    (B : (j : Fin E) → (Fin j.val → ι) → ℝ) :
    (k : Fin (D+E)) → (Fin k.val → ι) → ℝ :=
  gradedCollectArray wickProductGrade (wickProductArray A B)

theorem gradedMultiplyArrays_symmetric {D E : ℕ}
    (A : (i : Fin D) → (Fin i.val → ι) → ℝ)
    (B : (j : Fin E) → (Fin j.val → ι) → ℝ) (k : Fin (D+E)) :
    Symmetric (gradedMultiplyArrays A B k) :=
  symmetric_gradedCollectArray _ _ _

theorem gradedMultiplyArrays_eval {D E : ℕ}
    (A : (i : Fin D) → (Fin i.val → ι) → ℝ)
    (B : (j : Fin E) → (Fin j.val → ι) → ℝ) :
    gradedChaos (gradedMultiplyArrays A B) = gradedProduct A B := by
  classical
  unfold gradedMultiplyArrays gradedProduct
  rw [gradedCollectArray_eval _ _ wickProductGrade_lt, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro r _
  let C := contract (transportArray (leftSize r) (A i))
    (transportArray (rightSize r) (B j))
  let a := slotFactor (i.val-r.val) (j.val-r.val) r.val
  change chaosL2 (a • C) = a • chaosL2 C
  exact chaosL2_smul_array a C

#print axioms gradedMultiplyArrays_eval
end Green17.SymmetricChaos
