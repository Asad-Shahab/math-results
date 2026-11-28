module
public import Green17.PhysicalSliceExpansion
public import Green17.PhysicalSliceRoleRead

public section
open MeasureTheory Matrix Filter
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable (N : ℕ → ℕ) {m i : ℕ}

@[expose] noncomputable def physicalRawHeadMode (a : Fin m → ternaryPhaseSupport)
    (j : Fin 3) (h : Fin m → Fin 3) : ℝ :=
  ∏ b, ternaryNoiseScore (h b) ((a b).val j)

@[expose] noncomputable def physicalTernaryPrefixMode (a : Fin m → ternaryPhaseSupport)
    (j : Fin 3) (x : FullAtomSpace N i → ℝ) (s : Fin (N i)) (k : Fin 3) : ℝ :=
  if hs : s.val < m then ternaryNoiseScore k ((a ⟨s.val,hs⟩).val j) else
    if k = 0 then 1 else (((ternaryRoleSite (Fin (N i)) j)ᵀ *ᵥ x) (s,siteModeComponent k))

@[expose] noncomputable def physicalTernaryPrefixPolynomial (a : Fin m → ternaryPhaseSupport)
    (j : Fin 3) (c : (Fin (N i) → Fin 3) → ℝ) (x : FullAtomSpace N i → ℝ) : ℝ :=
  ∑ w, c w * ∏ s, physicalTernaryPrefixMode N a j x s (w s)

/-- On every genuine physical prefix, the mixed polynomial is exactly a
finite ternary score vector paired with the checked Gaussian coefficient slices. -/
theorem physicalTernaryPrefixPolynomial_ae (hm : m ≤ N i)
    (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ) (H : ∀ m, ℕ → Fin m → Fin 3) (d : ℕ → ℕ)
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0) (r₀ : ℕ)
    (r : (Fin m → Fin 3) → ℕ)
    (hc : ∀ h, c (r h) i = c r₀ i) (hh : ∀ h, H m (r h) = h)
    (a : Fin m → ternaryPhaseSupport) (j : Fin 3) :
    physicalTernaryPrefixPolynomial N a j (c r₀ i) =ᵐ[std (FullAtomSpace N i)] fun x =>
      ∑ h, physicalRawHeadMode a j h *
        complementPhysicalRole N (physicalComplementSliceL2 N c H d) m (r h) j i x := by
  classical
  have hread : ∀ᵐ x ∂std (FullAtomSpace N i), ∀ h : Fin m → Fin 3,
      complementPhysicalRole N (physicalComplementSliceL2 N c H d) m (r h) j i x =
        ∑ w, physicalComplementSlice N (c (r h)) (H m (r h)) i w * siteGaussianMode w
          ((physicalComplementMatrix N m i)ᵀ *ᵥ ((ternaryRoleSite (Fin (N i)) j)ᵀ *ᵥ x)) :=
    ae_all_iff.2 (fun h => physicalSliceRoleRead_ae N c H d hd m (r h) i j)
  filter_upwards [hread] with x hx
  unfold physicalTernaryPrefixPolynomial
  rw [physicalSplice_polynomial N hm (c r₀)]
  apply Finset.sum_congr rfl
  intro h _
  rw [hx h,hh h]
  congr 1
  · unfold physicalRawHeadMode
    apply Finset.prod_congr rfl
    intro b _
    unfold physicalTernaryPrefixMode
    have hb : (Fin.castLE hm b).val < m := b.isLt
    rw [dite_eq_left hb]
    rfl
  · apply Finset.sum_congr rfl
    intro t _
    unfold physicalComplementSlice
    rw [hc h]
    congr 1
    unfold siteGaussianMode
    apply Finset.prod_congr rfl
    intro b _
    unfold physicalTernaryPrefixMode
    rw [dite_eq_right (Nat.not_lt_of_ge b.property)]
    rw [physicalComplementMatrix_restrict]

#print axioms physicalTernaryPrefixPolynomial_ae
end Green17.PhaseHaar
