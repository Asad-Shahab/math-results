module
public import Green17.PhysicalRawRoleRead
public import Green17.PhysicalSliceExpansion

public section
open MeasureTheory Filter Matrix
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) {m i : ℕ}

@[expose] noncomputable def physicalGaussianHeadMode
    (h : Fin m → Fin 3) (j : Fin 3) (x : FullAtomSpace N i → ℝ) : ℝ :=
  ∏ b, if h b = 0 then 1 else globalPhysicalRawRoleL2 N hN ((b.val,siteModeComponent (h b)),j) i x

@[expose] noncomputable def physicalGaussianFullPolynomial
    (j : Fin 3) (c : (Fin (N i) → Fin 3) → ℝ) (x : FullAtomSpace N i → ℝ) : ℝ :=
  ∑ v, c v * siteGaussianMode v ((ternaryRoleSite (Fin (N i)) j)ᵀ *ᵥ x)

/-- The all-Gaussian experiment is literally the same polynomial at every
cutoff when Gaussian scores fill the prefix. -/
theorem physicalGaussianPrefixPolynomial_ae (hm : m ≤ N i)
    (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ)
    (H : ∀ m, ℕ → Fin m → Fin 3) (d : ℕ → ℕ)
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0) (r₀ : ℕ)
    (r : (Fin m → Fin 3) → ℕ)
    (hc : ∀ h, c (r h) i = c r₀ i) (hh : ∀ h, H m (r h) = h) (j : Fin 3) :
    physicalGaussianFullPolynomial N j (c r₀ i) =ᵐ[std (FullAtomSpace N i)] fun x =>
      ∑ h, physicalGaussianHeadMode N hN h j x *
        complementPhysicalRole N (physicalComplementSliceL2 N c H d) m (r h) j i x := by
  classical
  have hread : ∀ᵐ x ∂std (FullAtomSpace N i), ∀ h : Fin m → Fin 3,
      complementPhysicalRole N (physicalComplementSliceL2 N c H d) m (r h) j i x =
        ∑ w, physicalComplementSlice N (c (r h)) (H m (r h)) i w * siteGaussianMode w
          ((physicalComplementMatrix N m i)ᵀ *ᵥ ((ternaryRoleSite (Fin (N i)) j)ᵀ *ᵥ x)) :=
    ae_all_iff.2 (fun h => physicalSliceRoleRead_ae N c H d hd m (r h) i j)
  have hraw : ∀ᵐ x ∂std (FullAtomSpace N i), ∀ (b : Fin m) (k : Fin 2),
      globalPhysicalRawRoleL2 N hN ((b.val,k),j) i x =
        ((ternaryRoleSite (Fin (N i)) j)ᵀ *ᵥ x) (Fin.castLE hm b,k) := by
    apply ae_all_iff.2
    intro b
    apply ae_all_iff.2
    intro k
    have he : globalPhysicalSite N hN b.val i = Fin.castLE hm b := by
      rw [globalPhysicalSite,dite_eq_left (b.isLt.trans_le hm)]
      rfl
    filter_upwards [globalPhysicalRawRoleL2_ae N hN ((b.val,k),j) i] with x hx
    change globalPhysicalRawRoleL2 N hN ((b.val,k),j) i x =
      ((ternaryRoleSite (Fin (N i)) j)ᵀ *ᵥ x) (globalPhysicalSite N hN b.val i,k) at hx
    rwa [he] at hx
  filter_upwards [hread,hraw] with x hx hr
  let f (s : Fin (N i)) (k : Fin 3) := if k = 0 then 1 else
    ((ternaryRoleSite (Fin (N i)) j)ᵀ *ᵥ x) (s,siteModeComponent k)
  change (∑ v, c r₀ i v * ∏ s, f s (v s)) = _
  rw [physicalSplice_polynomial N hm (c r₀) f]
  apply Finset.sum_congr rfl
  intro h _
  rw [hx h,hh h]
  congr 1
  · unfold physicalGaussianHeadMode f
    apply Finset.prod_congr rfl
    intro b _
    rw [hr b (siteModeComponent (h b))]
  · apply Finset.sum_congr rfl
    intro t _
    unfold physicalComplementSlice
    rw [hc h]
    congr 1
    unfold siteGaussianMode f
    apply Finset.prod_congr rfl
    intro b _
    rw [physicalComplementMatrix_restrict]

#print axioms physicalGaussianPrefixPolynomial_ae
end Green17.PhaseHaar
