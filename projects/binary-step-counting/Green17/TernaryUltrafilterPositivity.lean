module
public import Green17.CascadeExactUnmarkedLaw
public import Green17.CascadeCountingClosure

public section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement CharacteristicModel

@[expose] def trivialCharacteristicLevel {N : ℕ → ℕ} : CharacteristicLevel N where
  Cells := Unit
  finiteCells := inferInstance
  label := fun _ _ => ()

set_option maxHeartbeats 1700000 in
/-- Every asymptotic count of dense marked ternary sets on the genuine
three-role progression law is positive. All limiting laws are produced
from the actual sets, without assuming a counting theorem. -/
theorem ternaryUltrafilter_positive
    (N : ℕ → ℕ) (U : Ultrafilter ℕ)
    (hN : ∀ i, 0 < N i) (hU : (U : Filter ℕ) ≤ atTop) (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (mark : ∀ i, TWord (N i) → Bool) (α : ℝ) (hα : 0 < α)
    (hDense : ∀ᶠ i in (U : Filter ℕ),
      α ≤ ∑ x : TWord (N i), if mark i x then tensorWordMass ternaryNoiseWeight x else 0)
    (c : ℂ) (hc : Tendsto (fun i => selfTernaryCorr (fun x : TWord (N i) => if mark i x then 1 else 0))
      (U : Filter ℕ) (𝓝 c)) :
    0 < c.re := by
  let e (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have he (k : ℕ) : 0 < e k := by unfold e; positivity
  have h0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let b : CharacteristicLevel N := trivialCharacteristicLevel
  let J := CascadeWitnessIndex U N mark e he b
  let A := cascadePhaseArray N U mark e he b
  obtain ⟨r,hr⟩ := exists_boundedPhase_retraction N (U : Filter ℕ)
  obtain ⟨ν,hν⟩ := exists_cascadeJointLimit N U mark e he b r
  let R := cascadeMarkedReadout N U mark e he b r
  let ξ := ν.map R
  let μ := cascadeLimitMarginal N U mark e he b ξ
  let W := modifiedCascadeWitness N U mark e he b
  have hR : Continuous R := continuous_cascadeMarkedReadout N U mark e he b r
  have hξ := cascadeMarkedReadout_tendsto N U mark e he b r ν hν
  have hMarg := cascadeLimit_marginal_tendsto N U mark e he b ξ hξ
  refine cascadePositive_of_unmarked_hitting N U mark e he b () (fun _ _ => rfl) h0 ξ hξ c hc ?_ ?_
  · intro Q hQ hp
    let j₀ := progressionCountingRole.symm 0
    have hσ : progressionCountingRole j₀ = 0 := progressionCountingRole.apply_symm_apply 0
    have hRole := congrArg ProbabilityMeasure.toMeasure (cascadeLimit_role_eq N U mark e he b ξ hξ j₀)
    have hm : (ξ : Measure (MarkedCascadeLimit J)).map (fun z => z j₀) = (μ : Measure ((J → ℂ) × Bool)) := hRole
    have hp' : 0 < (ν : Measure _) {z | cascadeRoleReadout N U mark e he b r z 0 ∈ Q} := by
      change 0 < ((μ : Measure ((J → ℂ) × Bool)).map Prod.fst) Q at hp
      rw [← hm, Measure.map_map measurable_fst (measurable_pi_apply j₀),
        Measure.map_apply (measurable_fst.comp (measurable_pi_apply j₀)) hQ] at hp
      change 0 < ((ν : Measure _).map R) _ at hp
      rw [Measure.map_apply hR.measurable ((measurable_fst.comp (measurable_pi_apply j₀)) hQ)] at hp
      change 0 < (ν : Measure _) {z | cascadeRoleReadout N U mark e he b r z (progressionCountingRole j₀) ∈ Q} at hp
      rwa [hσ] at hp
    have hHit := cascadeUnmarkedLaw_sameSet N U mark e he b r hN hU hGrow hr ν hν Q hQ hp'
    let B : Set (MarkedCascadeLimit J) := {z | ∀ j, (z j).1 ∈ Q}
    have hB : MeasurableSet B := by
      rw [show B = ⋂ j : Fin 3, (fun z : MarkedCascadeLimit J => (z j).1) ⁻¹' Q from Set.ofPred_forall _]
      exact MeasurableSet.iInter fun j => (measurable_fst.comp (measurable_pi_apply j)) hQ
    change 0 < ((ν : Measure _).map R) B
    rw [Measure.map_apply hR.measurable hB]
    exact hHit
  · let G : Set ((J → ℂ) × Bool) := Prod.snd ⁻¹' {true}
    have hG : IsClopen G := (isClopen_discrete ({true} : Set Bool)).preimage continuous_snd
    have hLim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      hMarg (show (μ : Measure _ ) (frontier G) = 0 by simp [hG.frontier_eq])
    have hReal := (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure ((J → ℂ) × Bool)) G)).comp hLim
    change 0 < ((μ : Measure ((J → ℂ) × Bool)) G).toReal
    apply hα.trans_le
    refine ge_of_tendsto hReal ?_
    filter_upwards [hDense] with i hi
    change α ≤ ((empiricalProbability (tensorWordMass ternaryNoiseWeight)
      (ternaryWordMass_mem (N i)).1 (ternaryWordMass_mem (N i)).2
      (fun w => (W i w,mark i w)) : Measure ((J → ℂ) × Bool)) G).toReal
    rw [empiricalProbability_toReal _ _ _ _ hG.1.measurableSet]
    refine hi.trans_eq ?_
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : mark i x = true <;> simp [G,hx]

#print axioms ternaryUltrafilter_positive
end Green17.PhaseHaar
