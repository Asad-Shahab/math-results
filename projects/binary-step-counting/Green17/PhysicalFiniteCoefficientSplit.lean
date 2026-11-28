module
public import Green17.PhaseHybridReindex
public import Green17.ContractionProfile
public import Green17.FiniteHeadGram

public section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {m n : ℕ}

@[expose] def physicalHeadSlice (c : (Fin (m+n) → Fin 3) → ℝ) (h : Fin m → Fin 3)
    (t : Fin n → Fin 3) : ℝ := c (appendWord h t)

theorem physicalHeadSlice_energy (c : (Fin (m+n) → Fin 3) → ℝ) :
    (∑ h : Fin m → Fin 3, ∑ t : Fin n → Fin 3, (physicalHeadSlice c h t)^2) = ∑ v, (c v)^2 := by
  rw [← Fintype.sum_prod_type (fun p : (Fin m → Fin 3) × (Fin n → Fin 3) =>
    (physicalHeadSlice c p.1 p.2)^2)]
  exact Fintype.sum_equiv appendWordEquiv _ _ (fun _ => rfl)

theorem product_mode_append_split (f : Fin (m+n) → Fin 3 → ℝ)
    (h : Fin m → Fin 3) (t : Fin n → Fin 3) :
    (∏ j, f j (appendWord h t j)) =
      (∏ i : Fin m, f (finSumFinEquiv (.inl i)) (h i)) *
      (∏ i : Fin n, f (finSumFinEquiv (.inr i)) (t i)) := by
  classical
  calc
    _ = ∏ j : Fin m ⊕ Fin n, f (finSumFinEquiv j) (Sum.elim h t j) := by
      apply Fintype.prod_equiv finSumFinEquiv.symm
      intro i
      obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
      cases j <;> simp [appendWord]
    _ = _ := by
      rw [Fintype.prod_sum_type]
      rfl

/-- Exact finite head expansion for the entire low-degree coefficient
polynomial. It applies jointly to any assigned Gaussian or ternary modes. -/
theorem physicalHeadSlice_expansion (f : Fin (m+n) → Fin 3 → ℝ)
    (c : (Fin (m+n) → Fin 3) → ℝ) :
    (∑ v, c v * ∏ j, f j (v j)) =
      ∑ h : Fin m → Fin 3, (∏ i : Fin m, f (finSumFinEquiv (.inl i)) (h i)) *
        (∑ t : Fin n → Fin 3, physicalHeadSlice c h t *
          ∏ i : Fin n, f (finSumFinEquiv (.inr i)) (t i)) := by
  calc
    _ = ∑ p : (Fin m → Fin 3) × (Fin n → Fin 3),
          c (appendWord p.1 p.2) * ∏ j, f j (appendWord p.1 p.2 j) :=
        Fintype.sum_equiv appendWordEquiv.symm _ _ (fun v => by
          change c v * (∏ j, f j (v j)) = c (appendWordEquiv (appendWordEquiv.symm v)) *
            ∏ j, f j (appendWordEquiv (appendWordEquiv.symm v) j)
          rw [Equiv.apply_symm_apply])
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [product_mode_append_split,physicalHeadSlice]
      ring

#print axioms physicalHeadSlice_expansion
#print axioms physicalHeadSlice_energy
end Green17.PhaseHaar
