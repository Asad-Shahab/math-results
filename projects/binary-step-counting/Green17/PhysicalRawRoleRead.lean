module
public import Green17.GlobalComplementRawLimits
public import Green17.InjectiveGaussianWord

public section
open MeasureTheory Matrix WithLp
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

theorem gradeOneCoordinateL2_ae {A : Type*} [Fintype A] [DecidableEq A] (v : A) :
    (chaosL2 (gradeOneCoordinate v).val.ofLp : (A → ℝ) → ℝ)
      =ᵐ[std A] fun x => x v := by
  let e : Fin 1 ↪ A := ⟨fun _ => v,fun _ _ _ => Subsingleton.elim _ _⟩
  have H := chaosL2_coefficients_ae (gradeOneCoordinate v).val.ofLp
  filter_upwards [H] with x hx
  rw [hx]
  change chaos (Pi.single (e : Fin 1 → A) (1:ℝ)) x = _
  rw [singleArray_chaos_injective_word]
  simp [e]
  rfl

theorem globalPhysicalRawRoleL2_ae (N : ℕ → ℕ) (hN : ∀ i, 0 < N i)
    (p : (ℕ × Fin 2) × Fin 3) (i : ℕ) :
    (globalPhysicalRawRoleL2 N hN p i : (FullAtomSpace N i → ℝ) → ℝ)
      =ᵐ[std (FullAtomSpace N i)] fun x =>
        ((ternaryRoleSite (Fin (N i)) p.2)ᵀ *ᵥ x) (globalPhysicalSite N hN p.1.1 i,p.1.2) := by
  let f := std_roleProjection_measurePreserving (ternaryRoleSite (Fin (N i)) p.2)
    (ternaryRoleSite_isometry p.2)
  exact (Lp.coeFn_compMeasurePreserving _ f).trans
    (f.quasiMeasurePreserving.ae_eq_comp (gradeOneCoordinateL2_ae _))

#print axioms globalPhysicalRawRoleL2_ae
end Green17.PhaseHaar
