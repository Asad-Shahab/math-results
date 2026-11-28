module
public import Green17.PhaseFiniteTightLimit
public import Green17.PhaseCylinderIndependence

/-! Joint Haar independence for a countable family of tight features, once
their empirical law has a weak limit. -/
public section
open MeasureTheory Filter Set
open scoped Topology
namespace Green17.PhaseHaar

variable {G S J M : Type*} [AddCommGroup G] [Countable G] [Countable J] {N : ℕ → ℕ}
variable (F : G →+ (S → ScalarPhaseArray N)) (D : Set (Fin 3 → S))
variable [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
variable (μ : Measure D) [IsProbabilityMeasure μ]

@[expose] noncomputable def empiricalCountableFeatures
    (y : (n : ℕ) → (Fin (N n) → D) → (J → ℂ)) (n : ℕ) :
    ProbabilityMeasure (phaseDual (phaseResonance F D) × (J → ℂ)) :=
  ⟨(Measure.pi fun _ : Fin (N n) => μ).map (fun x => (wordPhase F D n x,y n x)),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance⟩

/-- Bounded-degree approximation in every finite projection characterizes
Haar independence from the entire feature family. -/
theorem empiricalCountableFeatures_tight_independent
    (U : Ultrafilter ℕ) (K : AddSubgroup (ScalarPhaseArray N))
    (hK : ∀ a ∈ K, a ∈ boundedPhaseSubgroup N U → a = 0)
    (hF : ∀ g s, F g s ∈ K)
    (o : D) (ho : ∀ g j, F g (o.val j) = 0)
    (hμ : ∀ d : D, 0 < μ.real {d})
    (y : (n : ℕ) → (Fin (N n) → D) → (J → ℂ))
    (ξ : ProbabilityMeasure (phaseDual (phaseResonance F D) × (J → ℂ)))
    (hξ : Tendsto (empiricalCountableFeatures F D μ y) (U : Filter ℕ) (𝓝 ξ))
    (happrox : ∀ (s : Finset J) (ε : ℝ), 0 < ε → ∃ A : FeatureModes U N μ s M,
      ∀ᶠ n in (U : Filter ℕ),
        (∫ x : Fin (N n) → D, dist (s.restrict (y n x)) (A.eval n x) ∂(Measure.pi fun _ => μ)) < ε) :
    ξ.val = (phaseHaar (phaseResonance F D)).prod (ξ.val.map Prod.snd) := by
  have : IsProbabilityMeasure ξ.val := ξ.prop
  apply phase_independent_of_finite_feature_projections
  intro s
  let A := phaseDual (phaseResonance F D)
  let p : A × (J → ℂ) → A × (s → ℂ) := Prod.map id s.restrict
  have hsr : Continuous (s.restrict : (J → ℂ) → (s → ℂ)) :=
    continuous_pi (fun i => continuous_apply i.val)
  have hp : Continuous p := continuous_id.prodMap hsr
  have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hξ hp
  have hmap (n : ℕ) :
      (empiricalCountableFeatures F D μ y n).map p =
        empiricalPhaseFeatures F D μ (fun n x => s.restrict (y n x)) n := by
    apply Subtype.ext
    change ((Measure.pi fun _ => μ).map (fun x => (wordPhase F D n x,y n x))).map p =
      (Measure.pi fun _ => μ).map (fun x => (wordPhase F D n x,s.restrict (y n x)))
    rw [Measure.map_map hp.measurable (measurable_of_finite _)]
    rfl
  simp_rw [hmap] at hl
  have he := empiricalPhaseFeatures_tight_independent F D μ U K hK hF o ho hμ
    (fun n x => s.restrict (y n x)) (ξ.map p) hl (happrox s)
  change ξ.val.map p = (phaseHaar (phaseResonance F D)).prod ((ξ.val.map p).map Prod.snd) at he
  have hme :
      (ξ.val.map p).map Prod.snd = (ξ.val.map Prod.snd).map s.restrict := by
    rw [Measure.map_map measurable_snd hp.measurable,
      Measure.map_map hsr.measurable measurable_snd]
    rfl
  rw [hme] at he
  exact he

#print axioms empiricalCountableFeatures_tight_independent
end Green17.PhaseHaar
