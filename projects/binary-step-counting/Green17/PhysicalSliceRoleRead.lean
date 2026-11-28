module
public import Green17.PhysicalSliceGaussianLimits

public section
open MeasureTheory Filter Matrix
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable (N : ℕ → ℕ)
variable (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ)
variable (h : ∀ m, ℕ → Fin m → Fin 3)
variable (d : ℕ → ℕ)

theorem physicalSliceRoleRead_ae
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0) (m r i : ℕ) (j : Fin 3) :
    (complementPhysicalRole N (physicalComplementSliceL2 N c h d) m r j i :
      (FullAtomSpace N i → ℝ) → ℝ) =ᵐ[std (FullAtomSpace N i)] fun x =>
        ∑ w, physicalComplementSlice N (c r) (h m r) i w * siteGaussianMode w
          ((physicalComplementMatrix N m i)ᵀ *ᵥ ((ternaryRoleSite (Fin (N i)) j)ᵀ *ᵥ x)) := by
  let f := std_roleProjection_measurePreserving
    (ternaryRoleSite (Fin (N i)) j) (ternaryRoleSite_isometry j)
  let g := std_roleProjection_measurePreserving
    (physicalComplementMatrix N m i) (physicalComplementMatrix_isometry N m i)
  let p := physicalComplementSliceL2 N c h d m r i
  have hp := physicalComplementSliceL2_ae N c h d hd m r i
  have hg := (Lp.coeFn_compMeasurePreserving p g).trans (g.quasiMeasurePreserving.ae_eq hp)
  exact (Lp.coeFn_compMeasurePreserving _ f).trans (f.quasiMeasurePreserving.ae_eq hg)

#print axioms physicalSliceRoleRead_ae
end Green17.PhaseHaar
