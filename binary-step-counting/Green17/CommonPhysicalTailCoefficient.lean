module
public import Green17.ResidualRoleTailFactors

public section
open MeasureTheory Filter
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (d : ℕ → ℕ → ℕ) (A : ∀ m k, GradeFamilies (FullRoleSpace N) (d m k))
local notation "S" => (fun i => Fin (N i))
local notation "D" => (physicalResidualDegree (J := ℕ) (complementResidualDegree d))
local notation "B" => (physicalResidualCatalogue S U hU (globalPhysicalSite N hN)
  (complementResidualDegree d) (complementResidualFamily N d A))

set_option maxHeartbeats 800000 in
/-- Every completed physical coefficient now has one residual-and-later-raw
formula used by all roles of the enlarged Gaussian probability space. -/
theorem exists_commonPhysical_tailCoefficient
    (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (ξ : ProbabilityMeasure (ℕ → ℝ)) (hξ : TernaryMixedRoleMarginals S U D B ξ)
    (ν : ProbabilityMeasure (ℕ → ℝ))
    (hR : MeasurePreserving (coordinateRelabel complementResidualRename)
      (ξ : Measure (ℕ → ℝ)) (ν : Measure (ℕ → ℝ)))
    (m : ℕ)
    (hA : ∀ k, ∀ᶠ i in (U : Filter ℕ), gradeSiteSupported (physicalTailSites N m i) ((A m k).val i))
    (Z : Fin 3 → (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)
    (hZ : Z 0 ∈ Set.range (wickRestrictLp (complementRoleCoordinates m 0) (ν : Measure (ℕ → ℝ))))
    (f : (ℕ → ℝ) → ℝ) (hf : Measurable f)
    (hF : ∀ j, (Z j : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))] f ∘ wholeRoleRead j) :
    ∃ g : ((ℕ → ℝ) × RawLater (ℝ × ℝ) m) → ℝ, Measurable g ∧
      ∀ j, (Z j : (ℕ → ℝ) → ℝ) ∘ coordinateRelabel complementResidualRename
        =ᵐ[(ξ : Measure (ℕ → ℝ))] g ∘ residualLaterPairRead m j := by
  let v := (Lp.compMeasurePreservingₗᵢ ℝ (coordinateRelabel complementResidualRename) hR) (Z 0)
  have hs := physicalResidual_coefficients_supported N hN U hU d A hGrow ξ hξ ν hR m 0 hA (Z 0) hZ
  obtain ⟨g₀,hg₀,hvg⟩ := wickRestrictLp_exists_measurable_factor _ _ v hs
  obtain ⟨read,hr,he⟩ := residualTailRead_factor m 0
  let g := g₀ ∘ read
  refine ⟨g,hg₀.comp hr,fun j => ?_⟩
  have hv : (v : (ℕ → ℝ) → ℝ) =ᵐ[(ξ : Measure (ℕ → ℝ))]
      g ∘ residualLaterPairRead m 0 := by simpa only [he,Function.comp_assoc,g] using hvg
  have readZ (j : Fin 3) := hR.quasiMeasurePreserving.ae_eq_comp (hF j)
  have hw : ∀ j, (Z j : (ℕ → ℝ) → ℝ) ∘ coordinateRelabel complementResidualRename
     =ᵐ[(ξ : Measure (ℕ → ℝ))] (f ∘ (coordinateRelabel (fun n =>
        Encodable.encode (complementResidualEmbed (wholeRoleKeyAt n))))) ∘ enlargedRoleRead j := by
    intro j
    have H := readZ j
    rwa [Function.comp_assoc,wholeRoleRead_of_enlarged,← Function.comp_assoc] at H
  have h₀ := ((Lp.coeFn_compMeasurePreserving (Z 0) hR).symm.trans hv)
  rw [residualLaterPairRead_of_enlarged,← Function.comp_assoc] at h₀
  have h := (hw 0).symm.trans h₀
  have hm j : Measurable (enlargedRoleRead j) := measurable_coordinateRelabel _
  have hI (j : Fin 3) : (ξ : Measure (ℕ → ℝ)).map (enlargedRoleRead 0) =
      (ξ : Measure (ℕ → ℝ)).map (enlargedRoleRead j) :=
    congrArg ProbabilityMeasure.toMeasure
      (ternaryMixedRole_sameMarginal S U hU D B ξ hξ enlargedRoleKeyAt 0 j)
  have ha := role_factor_ae_of_sameLaw (ξ : Measure (ℕ → ℝ)) _ _ (hm 0) (hm j) (hI j) _ _
    (hf.comp (measurable_coordinateRelabel _)) ((hg₀.comp hr).comp (measurable_residualLaterFromWhole m)) h
  apply (hw j).trans
  rwa [residualLaterPairRead_of_enlarged,← Function.comp_assoc]

#print axioms exists_commonPhysical_tailCoefficient
end Green17.PhaseHaar
