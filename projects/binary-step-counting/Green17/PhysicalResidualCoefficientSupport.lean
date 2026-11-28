module
public import Green17.PhysicalResidualCoordinateSupport
public import Green17.CoordinateReadComposition
public import Green17.GlobalComplementLimits

public section
open MeasureTheory Filter
open scoped Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i)
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (d : ℕ → ℕ → ℕ) (A : ∀ m k, GradeFamilies (FullRoleSpace N) (d m k))
local notation "S" => (fun i => Fin (N i))
local notation "D" => (physicalResidualDegree (J := ℕ) (complementResidualDegree d))
local notation "B" => (physicalResidualCatalogue S U hU (globalPhysicalSite N hN)
  (complementResidualDegree d) (complementResidualFamily N d A))

set_option maxHeartbeats 1000000 in
/-- A completed limit of Wick coefficients from a physical complement
depends only on the projected residual and that same role's later raw scores. -/
theorem physicalResidual_coefficients_supported
    (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (ξ : ProbabilityMeasure (ℕ → ℝ)) (hξ : TernaryMixedRoleMarginals S U D B ξ)
    (ν : ProbabilityMeasure (ℕ → ℝ))
    (hR : MeasurePreserving (coordinateRelabel complementResidualRename)
      (ξ : Measure (ℕ → ℝ)) (ν : Measure (ℕ → ℝ)))
    (m : ℕ) (j : Fin 3)
    (hA : ∀ k, ∀ᶠ i in (U : Filter ℕ), gradeSiteSupported (physicalTailSites N m i) ((A m k).val i))
    (Z : (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)
    (hZ : Z ∈ Set.range (wickRestrictLp (complementRoleCoordinates m j) (ν : Measure (ℕ → ℝ)))) :
    (Lp.compMeasurePreservingₗᵢ ℝ (coordinateRelabel complementResidualRename) hR) Z ∈
      Set.range (wickRestrictLp (residualTailCoordinates m j) (ξ : Measure (ℕ → ℝ))) := by
  apply coordinateRead_restrictLp_range _ _ _ _ _ hR Z hZ
  rintro ⟨p, hp⟩
  obtain ⟨k,rfl⟩ := hp
  let n := rawResidualOriginalLabel m k
  let a := sameRoleLpCoordinate S U D B ξ hξ j n
  have ha := physicalResidual_originalCoordinate_supported N hN U hU d A hGrow ξ hξ m k j (hA k)
  obtain ⟨f,hf,hAF⟩ := wickRestrictLp_exists_measurable_factor _ _ a ha
  refine ⟨f,hf,?_⟩
  have ha' := sameRoleLpCoordinate_ae S U D B ξ hξ j n
  change (fun x : ℕ → ℝ => x (complementResidualRename
    (ternaryMixedRoleLabel (Sum.inr ⟨m,k⟩ : GlobalPhysicalLabel (fun _ => ℕ)) j))) =ᵐ[_] _
  rw [complementResidualRename_role]
  exact ha'.symm.trans hAF

#print axioms physicalResidual_coefficients_supported
end Green17.PhaseHaar
