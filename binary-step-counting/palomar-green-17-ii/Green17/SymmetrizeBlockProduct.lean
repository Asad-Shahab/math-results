module
public import Green17.PrimitiveFlattenPairing

public section
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d p q : ℕ}

theorem symmetric_array_pairing_ext {A B : (Fin d → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B)
    (h : ∀ C : (Fin d → ι) → ℝ, Symmetric C → wordPairing C A = wordPairing C B) :
    A = B := by
  let C : (Fin d → ι) → ℝ := fun u => A u - B u
  have hC : Symmetric C := by intro u σ; change A (u ∘ σ) - B (u ∘ σ) = A u - B u; rw [hA,hB]
  have hz : (∑ u, C u ^ 2) = 0 := by
    calc
      _ = wordPairing C A - wordPairing C B := by
        unfold wordPairing
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro u _
        dsimp [C]
        ring
      _ = 0 := sub_eq_zero.mpr (h C hC)
  funext u
  have hu : C u ^ 2 ≤ 0 := hz ▸ Finset.single_le_sum
    (f := fun j => C j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ u)
  change (A u - B u)^2 ≤ 0 at hu
  nlinarith

/-- A final symmetrization subsumes any prior blockwise symmetrizations. -/
theorem symmetrize_append_symmetrize_blocks
    (A : (Fin p → ι) → ℝ) (B : (Fin q → ι) → ℝ) :
    symmetrize (appendTensor (symmetrize A) (symmetrize B)) =
      symmetrize (appendTensor A B) := by
  apply symmetric_array_pairing_ext (symmetric_symmetrize _) (symmetric_symmetrize _)
  intro C hC
  rw [wordPairing_symmetrize_right hC,wordPairing_symmetrize_right hC,
    wordPairing_appendTensor_symmetrize_blocks hC]

#print axioms symmetrize_append_symmetrize_blocks
end Green17.SymmetricChaos
