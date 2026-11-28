module
public import Green17.ResidualRoleTailFactors
public import Green17.HybridRawScoreModel

public section
open MeasureTheory Filter ProbabilityTheory
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

theorem residueLaterProjection_preserving (γ : Measure (ℕ → ℝ)) [SFinite γ] (m : ℕ) :
    MeasurePreserving (Prod.map id (rawTail (B := ℝ × ℝ) m)) (roleRawProd γ true)
      (γ.prod (rawLaterLaw gaussianPairMeasure m)) := by
  let α : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ : ℕ => gaussianPairMeasure)
  change MeasurePreserving (Prod.map id (rawTail (B := ℝ × ℝ) m)) (γ.prod α) _
  letI : IsProbabilityMeasure α := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => gaussianPairMeasure))
  have hp : MeasurePreserving (rawTail (B := ℝ × ℝ) m) α (rawLaterLaw gaussianPairMeasure m) :=
    ⟨measurable_rawTail m,rfl⟩
  exact (MeasurePreserving.id γ).prod hp

theorem residualCoefficient_memLp_of_read
    (ξ ν : Measure (ℕ → ℝ)) (r : ℕ → ℕ)
    (hr : MeasurePreserving (coordinateRelabel r) ξ ν)
    (Z : (ℕ → ℝ) →₂[ν] ℝ)
    (γ : Measure (ℕ → ℝ)) [SFinite γ] (m : ℕ) (j : Fin 3)
    (hLaw : MeasurePreserving (residualRoleProductRead j) ξ (roleRawProd γ true))
    (c : (ℕ → ℝ) × GaussianRawTail m → ℝ) (hc : Measurable c)
    (h : (Z : (ℕ → ℝ) → ℝ) ∘ coordinateRelabel r =ᵐ[ξ] c ∘ residualLaterPairRead m j) :
    MemLp c 2 (γ.prod (rawLaterLaw gaussianPairMeasure m)) := by
  have mp : MeasurePreserving (residualLaterPairRead m j) ξ (γ.prod (rawLaterLaw gaussianPairMeasure m)) :=
    (residueLaterProjection_preserving γ m).comp hLaw
  rw [← mp.map_eq]
  exact (memLp_map_measure_iff hc.aestronglyMeasurable mp.aemeasurable).2
    ((memLp_congr_ae h).mp ((Lp.memLp Z).comp_measurePreserving hr))

#print axioms residualCoefficient_memLp_of_read
end Green17.PhaseHaar
