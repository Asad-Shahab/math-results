module
public import Green17.OuterMarginal
public import Green17.RestrictionFourthAverage

/-! The concrete uniform symmetric ternary sublaw satisfies the restricted
mixed-to-pure swap estimate. -/
public section
open scoped BigOperators
namespace Green17

@[expose] noncomputable def symUniform {I : Type*} : I → Sym3 → ℝ := fun _ _ => 1 / 3

theorem symUniform_nonneg {I : Type*} (i : I) (a : Sym3) :
    0 ≤ symUniform i a := by norm_num [symUniform]

theorem wordSwapEnergy_symUniform_eq {I : Type*} [Fintype I] [DecidableEq I]
    (f g : (I → Sym3) → ℂ) :
    wordSwapEnergy symUniform f g =
      ∑ p : (I → Sym3) × (I → Sym3),
        ((1 : ℝ)/9)^(Fintype.card I) *
          ‖swapAverage (fun q => f q.1 * g q.2) p‖^2 := by
  rw [wordSwapEnergy_eq_gram_sq]
  apply Finset.sum_congr rfl
  intro p _
  simp only [symUniform, Finset.prod_const, Finset.card_univ, ← mul_pow]
  norm_num

/-- Fourth-power estimate for one of the restricted ternary symmetric
correlations: only the two surviving outer sections enter pure swap energies. -/
theorem symmetric_restricted_fourth_le {I : Type*} [Fintype I] [DecidableEq I]
    (f₁ f₃ : (I → Sym3) → ℂ) (g : (I → SymmetricPathAtom) → ℂ)
    (hg : ∀ S x, g (swapSymmetricWord S x) = g x) (hg1 : ∀ x, ‖g x‖ ≤ 1) :
    ‖∑ x : I → SymmetricPathAtom,
      (∏ i, (symmetricAtomMass (x i) : ℂ)) *
        ((f₁ (outerWordPair x).1 * f₃ (outerWordPair x).2) * g x)‖ ^ 4 ≤
      wordSwapEnergy symUniform f₁ f₁ * wordSwapEnergy symUniform f₃ f₃ := by
  have h := symmetric_restricted_swap_square_le
    (fun p => f₁ p.1 * f₃ p.2) g hg hg1
  rw [← wordSwapEnergy_symUniform_eq f₁ f₃] at h
  calc
    _ = (_ ^ 2) ^ 2 := by ring
    _ ≤ wordSwapEnergy symUniform f₁ f₃ ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h 2
    _ ≤ _ := wordSwapEnergy_mixed_sq_le symUniform _ _ symUniform_nonneg

end Green17
