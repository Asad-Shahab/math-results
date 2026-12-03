module
public import Green17.JointHybridCombineTests
public import Green17.CountableInfluenceOrder
public import Green17.PhaseHybridReindex

public section
open scoped BigOperators
namespace Green17.PhaseHaar

theorem siteModeDegree_eq_varyingDegree {n : ℕ} (w : Fin n → Fin 3) :
    siteModeDegree w = varyingDegree w := by
  classical
  simp [siteModeDegree,varyingDegree,Fintype.card_subtype]

theorem reindexPhaseCoefficients_energy {n : ℕ} (e : Equiv.Perm (Fin n))
    (c : (Fin n → Fin 3) → ℝ) :
    (∑ w, (reindexPhaseCoefficients e c w)^2) = ∑ w, (c w)^2 :=
  Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl _)) _ _ (fun _ => rfl)

theorem smoothPhase_scale (t θ : ℝ) : smoothPhase 1 (t * θ) = smoothPhase t θ := by
  simp [smoothPhase]

#print axioms reindexPhaseCoefficients_energy
#print axioms siteModeDegree_eq_varyingDegree
end Green17.PhaseHaar
