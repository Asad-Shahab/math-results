module
public import Green17.TernaryLowDegreeProjection
public import Mathlib.Tactic.FinCases

/-! Finite characteristic-factor identities for the ternary counting law. -/
public section
open scoped BigOperators
namespace Green17
open Classical

theorem ternaryBaseMass_cycle (a b c : Fin 3) :
    ternaryBaseMass a b c = ternaryBaseMass b c a := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [ternaryBaseMass,ternaryAtomSupport]

theorem ternaryTensor_cycle {n : ℕ} (f g h : (Fin n → Fin 3) → ℂ) :
    tensorCorr ternaryBaseMass f g h = tensorCorr ternaryBaseMass g h f := by
  rw [tensorCorr_swap_left, tensorCorr_swap_endpoints]
  congr 1
  funext a b c
  exact ternaryBaseMass_cycle c a b

theorem tensorCorr_telescope {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (w : A → A → A → ℝ) (f g : (I → A) → ℂ) :
    tensorCorr w f f f - tensorCorr w g g g =
      tensorCorr w (fun x => f x-g x) f f +
      tensorCorr w g (fun x => f x-g x) f +
      tensorCorr w g g (fun x => f x-g x) := by
  unfold tensorCorr
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  ring

/-- If a bounded residual is small against every bounded pair in the middle
role, cyclic symmetry controls replacement in all three roles. -/
theorem ternary_replace_three_roles {n : ℕ} (f g : (Fin n → Fin 3) → ℂ)
    (ε : ℝ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1)
    (h : ∀ B C : (Fin n → Fin 3) → ℂ, (∀ x, ‖B x‖ ≤ 1) → (∀ x, ‖C x‖ ≤ 1) →
      ‖tensorCorr ternaryBaseMass B (fun x => f x-g x) C‖ ≤ ε) :
    ‖tensorCorr ternaryBaseMass f f f - tensorCorr ternaryBaseMass g g g‖ ≤ 3*ε := by
  rw [tensorCorr_telescope]
  let R := fun x => f x-g x
  have H₁ : ‖tensorCorr ternaryBaseMass R f f‖ ≤ ε := by
    rw [← ternaryTensor_cycle f R f]
    exact h f f hf hf
  have H₂ : ‖tensorCorr ternaryBaseMass g R f‖ ≤ ε := h g f hg hf
  have H₃ : ‖tensorCorr ternaryBaseMass g g R‖ ≤ ε := by
    rw [ternaryTensor_cycle g g R]
    exact h g g hg hg
  have H₄ := norm_add_le (tensorCorr ternaryBaseMass R f f) (tensorCorr ternaryBaseMass g R f)
  exact (norm_add_le _ _).trans (by linarith [H₄,H₃,H₂,H₁])

#print axioms ternary_replace_three_roles
end Green17
