module
public import Green17.PhaseGeneratedGroup
public import Green17.CountableProjectiveLimits

/-! Existence and independence of the compact generated phase law jointly
with a countable feature deck, at the level of every finite cylinder. -/
public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace Green17.PhaseHaar

variable {G S J M : Type*} [AddCommGroup G] [Countable G] [Countable J] {N : ℕ → ℕ}
variable (F : G →+ (S → ScalarPhaseArray N)) (D : Set (Fin 3 → S))
variable [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
variable (μ : Measure D) [IsProbabilityMeasure μ]

theorem exists_independent_phase_projective_model
    (U : Ultrafilter ℕ) (K : AddSubgroup (ScalarPhaseArray N))
    (hK : ∀ a ∈ K, a ∈ boundedPhaseSubgroup N U → a = 0)
    (hF : ∀ g s, F g s ∈ K)
    (o : D) (ho : ∀ g j, F g (o.val j) = 0)
    (hμ : ∀ d : D, 0 < μ.real {d})
    (y : (n : ℕ) → (Fin (N n) → D) → (J → ℂ))
    (B : J → ℝ≥0∞) (hB : ∀ j, B j ≠ ∞)
    (hmom : ∀ j, ∀ᶠ n in (U : Filter ℕ),
      (∫⁻ x, ENNReal.ofReal (‖x.2 j‖ ^ 2) ∂(empiricalCountableFeatures F D μ y n).val) ≤ B j)
    (happrox : ∀ (s : Finset J) (ε : ℝ), 0 < ε → ∃ A : FeatureModes U N μ s M,
      ∀ᶠ n in (U : Filter ℕ),
        (∫ x : Fin (N n) → D, dist (s.restrict (y n x)) (A.eval n x) ∂(Measure.pi fun _ => μ)) < ε) :
    ∃ ξ : ProbabilityMeasure (phaseDual (phaseResonance F D) × (J → ℂ)),
      ξ.val = (phaseHaar (phaseResonance F D)).prod (ξ.val.map Prod.snd) ∧
      ∀ s : Finset J, Tendsto (empiricalPhaseFeatures F D μ (fun n x => s.restrict (y n x)))
        (U : Filter ℕ) (𝓝 (ξ.map (Prod.map id s.restrict))) := by
  let A := phaseDual (phaseResonance F D)
  let P := empiricalCountableFeatures F D μ y
  obtain ⟨ξ,hξ⟩ := countable_projective_limit_of_eventual_second_moment
      (E := fun _ : J => ℂ) U P B hB hmom
  have hl : ∀ s : Finset J,
      Tendsto (empiricalPhaseFeatures F D μ (fun n x => s.restrict (y n x)))
        (U : Filter ℕ) (𝓝 (ξ.map (Prod.map id s.restrict))) := by
    intro s
    let p : A × (J → ℂ) → A × (s → ℂ) := Prod.map id s.restrict
    have hsr : Continuous (s.restrict : (J → ℂ) → (s → ℂ)) :=
      continuous_pi (fun i => continuous_apply i.val)
    have hp : Continuous p := continuous_id.prodMap hsr
    apply (hξ s).congr'
    refine Eventually.of_forall fun n => ?_
    apply Subtype.ext
    change ((Measure.pi fun _ => μ).map (fun x => (wordPhase F D n x,y n x))).map p =
      (Measure.pi fun _ => μ).map (fun x => (wordPhase F D n x,s.restrict (y n x)))
    rw [Measure.map_map hp.measurable (measurable_of_finite _)]
    rfl
  refine ⟨ξ,?_,hl⟩
  have : IsProbabilityMeasure ξ.val := ξ.prop
  apply phase_independent_of_finite_feature_projections
  intro s
  let p : A × (J → ℂ) → A × (s → ℂ) := Prod.map id s.restrict
  have hsr : Continuous (s.restrict : (J → ℂ) → (s → ℂ)) :=
    continuous_pi (fun i => continuous_apply i.val)
  have hp : Continuous p := continuous_id.prodMap hsr
  have he := empiricalPhaseFeatures_tight_independent F D μ U K hK hF o ho hμ
    (fun n x => s.restrict (y n x)) (ξ.map p) (hl s) (happrox s)
  change ξ.val.map p = (phaseHaar (phaseResonance F D)).prod ((ξ.val.map p).map Prod.snd) at he
  have hme : (ξ.val.map p).map Prod.snd = (ξ.val.map Prod.snd).map s.restrict := by
    rw [Measure.map_map measurable_snd hp.measurable,
      Measure.map_map hsr.measurable measurable_snd]
    rfl
  rw [hme] at he
  exact he

#print axioms exists_independent_phase_projective_model
end Green17.PhaseHaar
