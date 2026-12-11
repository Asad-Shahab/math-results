module
public import Green17.SwapInverseBase

/-! Finite domination and the raw/left/right alternative in a common
positive-probability stopping event. -/
public section
open scoped BigOperators
namespace Green17
open Classical

@[expose] noncomputable def finiteEventMass {X : Type*} [Fintype X]
    (μ : X → ℝ) (A : X → Prop) : ℝ := ∑ x, if A x then μ x else 0

theorem finiteEventMass_le_three {X : Type*} [Fintype X]
    (μ : X → ℝ) (A B C D : X → Prop) (hμ : ∀ x, 0 ≤ μ x)
    (h : ∀ x, A x → B x ∨ C x ∨ D x) :
    finiteEventMass μ A ≤ finiteEventMass μ B+finiteEventMass μ C+finiteEventMass μ D := by
  unfold finiteEventMass
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases hA : A x
  · rcases h x hA with hB | hC | hD
    · simp only [hA,hB,ite_true]
      have h₁ : 0 ≤ if C x then μ x else 0 := by split <;> simp [hμ]
      have h₂ : 0 ≤ if D x then μ x else 0 := by split <;> simp [hμ]
      linarith
    · simp only [hA,hC,ite_true]
      have h₁ : 0 ≤ if B x then μ x else 0 := by split <;> simp [hμ]
      have h₂ : 0 ≤ if D x then μ x else 0 := by split <;> simp [hμ]
      linarith
    · simp only [hA,hD,ite_true]
      have h₁ : 0 ≤ if B x then μ x else 0 := by split <;> simp [hμ]
      have h₂ : 0 ≤ if C x then μ x else 0 := by split <;> simp [hμ]
      linarith
  · simp only [hA,ite_false]
    exact add_nonneg (add_nonneg (by split <;> simp [hμ]) (by split <;> simp [hμ]))
      (by split <;> simp [hμ])

theorem finiteEventMass_three_pigeonhole {X : Type*} [Fintype X]
    (μ : X → ℝ) (A B C D : X → Prop) (hμ : ∀ x, 0 ≤ μ x)
    (h : ∀ x, A x → B x ∨ C x ∨ D x) (m : ℝ) (hm : m ≤ finiteEventMass μ A) :
    m/3 ≤ finiteEventMass μ B ∨ m/3 ≤ finiteEventMass μ C ∨ m/3 ≤ finiteEventMass μ D := by
  have H := hm.trans (finiteEventMass_le_three μ A B C D hμ h)
  by_contra! hh
  obtain ⟨hB,hC,hD⟩ := hh
  linarith

theorem finiteEventMass_mul_le_expectation {X : Type*} [Fintype X]
    (μ : X → ℝ) (A : X → Prop) (H : X → ℝ) (k : ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hH : ∀ x, 0 ≤ H x) (h : ∀ x, A x → k ≤ H x) :
    finiteEventMass μ A*k ≤ ∑ x, μ x*H x := by
  unfold finiteEventMass
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : A x
  · exact (by simpa only [hx,ite_true] using mul_le_mul_of_nonneg_left (h x hx) (hμ x))
  · exact (by simpa only [hx,ite_false,zero_mul] using mul_nonneg (hμ x) (hH x))

end Green17
#print axioms Green17.finiteEventMass_three_pigeonhole
#print axioms Green17.finiteEventMass_mul_le_expectation
