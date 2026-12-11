module
public import Green17.FiniteObservationMeasureExtension
public import Green17.PhaseFiniteTightLimit

public section
open Filter MeasureTheory Set
open scoped Topology
namespace Green17.PhaseHaar
open Green17.CharacteristicRefinement

variable {G S K : Type*} [AddCommGroup G] [Countable G] [Countable K] {N : ℕ → ℕ}
variable (F : G →+ (S → ScalarPhaseArray N)) (D : Set (Fin 3 → S))
variable [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
variable (μ : Measure D) [IsProbabilityMeasure μ]

@[expose] noncomputable def countablePhaseFeatures
    (y : (n : ℕ) → (Fin (N n) → D) → (K → ℂ)) (n : ℕ) :
    ProbabilityMeasure (phaseDual (phaseResonance F D) × (K → ℂ)) :=
  ⟨(Measure.pi fun _ : Fin (N n) => μ).map (fun x => (wordPhase F D n x,y n x)),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance⟩

theorem countablePhaseFeatures_map_finite
    (y : (n : ℕ) → (Fin (N n) → D) → (K → ℂ)) (s : Finset K) (n : ℕ) :
    (countablePhaseFeatures F D μ y n).map (Prod.map id (finiteObservation s)) =
      empiricalPhaseFeatures F D μ (fun n x => finiteObservation s (y n x)) n := by
  classical
  apply Subtype.ext
  change (((Measure.pi fun _ : Fin (N n) => μ).map
    (fun x => (wordPhase F D n x,y n x))).map (Prod.map id (finiteObservation s))) = _
  rw [Measure.map_map (measurable_id.prodMap (measurable_finiteObservation s)) (measurable_of_finite _)]
  rfl

/-- Independently identify the phase factor on every finite observation. No
uniform degree bound across the entire countable witness list is required. -/
theorem countablePhaseFeatures_limit_independent
    (U : Ultrafilter ℕ) (L : AddSubgroup (ScalarPhaseArray N))
    (hL : ∀ a ∈ L, a ∈ boundedPhaseSubgroup N (U : Filter ℕ) → a = 0)
    (hF : ∀ g s, F g s ∈ L)
    (o : D) (ho : ∀ g j, F g (o.val j) = 0)
    (hμ : ∀ d : D, 0 < μ.real {d})
    (y : (n : ℕ) → (Fin (N n) → D) → (K → ℂ))
    (ξ : ProbabilityMeasure (phaseDual (phaseResonance F D) × (K → ℂ)))
    (hξ : ∀ s : Finset K, Tendsto (empiricalPhaseFeatures F D μ (fun n x => finiteObservation s (y n x)))
      (U : Filter ℕ) (𝓝 (ξ.map (Prod.map id (finiteObservation s)))))
    (M : Finset K → Type*)
    (happrox : ∀ (s : Finset K) (ε : ℝ), 0 < ε → ∃ A : FeatureModes U N μ s (M s),
      ∀ᶠ n in (U : Filter ℕ),
        (∫ x : Fin (N n) → D, dist (finiteObservation s (y n x)) (A.eval n x)
          ∂(Measure.pi fun _ => μ)) < ε) :
    ξ.val = (phaseHaar (phaseResonance F D)).prod (ξ.val.map Prod.snd) := by
  classical
  let R := phaseResonance F D
  letI : IsProbabilityMeasure ξ.val := ξ.property
  have : IsProbabilityMeasure (ξ.val.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  apply baseCountableObservation_measure_ext
  intro s
  let q := finiteObservation (E := ℂ) s
  let Q := Prod.map (id : phaseDual R → phaseDual R) q
  have hq : Measurable q := measurable_finiteObservation s
  have hQ : Measurable Q := measurable_id.prodMap hq
  have h := empiricalPhaseFeatures_tight_independent F D μ U L hL hF o ho hμ
    (fun n x => q (y n x)) (ξ.map Q) (hξ s) (happrox s)
  change (ξ.map Q).val = ((phaseHaar R).prod (ξ.val.map Prod.snd)).map Q
  have hc : (ξ.map Q).val.map Prod.snd = (ξ.val.map Prod.snd).map q := by
    change (ξ.val.map Q).map Prod.snd = _
    rw [Measure.map_map measurable_snd hQ,Measure.map_map hq measurable_snd]
    rfl
  rw [hc] at h
  rw [h]
  rw [← Measure.map_prod_map _ _ measurable_id hq]
  simp [R]

#print axioms countablePhaseFeatures_limit_independent
end Green17.PhaseHaar
