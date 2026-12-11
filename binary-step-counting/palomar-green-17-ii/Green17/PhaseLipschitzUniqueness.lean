module
public import Green17.PhaseMixedUniqueness
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! It is enough to test Lipschitz cylinder functions: no moment-determinacy
claim is made for the non-phase variables. -/
public section
open MeasureTheory Filter Set BoundedContinuousFunction
open scoped Topology ENNReal
namespace Green17.PhaseHaar

variable {A E : Type*} [AddCommGroup A] [Countable A]
variable [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
variable (R : AddSubgroup A)

theorem phaseMixed_lipschitz_measure_ext
    (μ ν : Measure (phaseDual R × E)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (a : A) (g : E →ᵇ ℝ), (∃ L, LipschitzWith L g) →
      (∫ z, g z.2 • phaseTest R a z.1 ∂μ) =
        ∫ z, g z.2 • phaseTest R a z.1 ∂ν) : μ = ν := by
  apply Measure.ext_prod
  intro S T hS hT
  let proj (ρ : Measure (phaseDual R × E)) := (ρ.restrict (Prod.fst ⁻¹' S)).map Prod.snd
  have hpart (ρ : Measure (phaseDual R × E)) (U : Set E) (hU : MeasurableSet U) :
      proj ρ U = ρ (S ×ˢ U) := by
    rw [show proj ρ = (ρ.restrict (Prod.fst ⁻¹' S)).map Prod.snd from rfl,
      Measure.map_apply measurable_snd hU,Measure.restrict_apply (measurable_snd hU)]
    congr 1
    ext z
    simp [and_comm]
  have fin (ρ : Measure (phaseDual R × E)) [IsFiniteMeasure ρ] : IsFiniteMeasure (proj ρ) :=
    ⟨by rw [hpart ρ univ MeasurableSet.univ]; exact measure_lt_top _ _⟩
  have : IsFiniteMeasure (proj μ) := fin μ
  have : IsFiniteMeasure (proj ν) := fin ν
  have hclosed (U : Set E) (hU : IsClosed U) : proj μ U = proj ν U := by
    let δ (n : ℕ) : ℝ := 1/(n+1)
    have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
    have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    let q (n : ℕ) := thickenedIndicator (hδ n) U
    let g (n : ℕ) : E →ᵇ ℝ := (q n).comp NNReal.toReal NNReal.isometry_coe.lipschitzWith
    have hreal (n : ℕ) (x : E) : g n x = (q n x : ℝ) := rfl
    have hg (n : ℕ) : ∀ x, 0 ≤ g n x := fun x => NNReal.coe_nonneg _
    have hl (n : ℕ) : ∃ L, LipschitzWith L (g n) :=
      ⟨_,NNReal.isometry_coe.lipschitzWith.comp (lipschitzWith_thickenedIndicator (hδ n) U)⟩
    have he (ρ : Measure (phaseDual R × E)) (n : ℕ) :
        ((ρ.withDensity (fun z => ENNReal.ofReal (g n z.2))).map Prod.fst) S =
        ∫⁻ x, (q n x : ℝ≥0∞) ∂(proj ρ) := by
      rw [Measure.map_apply measurable_fst hS,withDensity_apply _ (measurable_fst hS)]
      change _ = ∫⁻ x, (q n x : ℝ≥0∞) ∂((ρ.restrict (Prod.fst ⁻¹' S)).map Prod.snd)
      rw [lintegral_map (q n).continuous.measurable.coe_nnreal_ennreal measurable_snd]
      simp_rw [hreal,ENNReal.ofReal_coe_nnreal]
    have hi (n : ℕ) :
        (∫⁻ x, (q n x : ℝ≥0∞) ∂(proj μ)) = ∫⁻ x, (q n x : ℝ≥0∞) ∂(proj ν) := by
      rw [← he μ n,← he ν n]
      exact congrArg (fun ρ : Measure (phaseDual R) => ρ S)
        (phaseWeighted_measure_ext R μ ν (g n) (hg n) (fun a => h a (g n) (hl n)))
    have h1 := tendsto_lintegral_thickenedIndicator_of_isClosed (proj μ) hU hδ hlim
    have h2 := tendsto_lintegral_thickenedIndicator_of_isClosed (proj ν) hU hδ hlim
    change Tendsto (fun n => ∫⁻ x, (q n x : ℝ≥0∞) ∂(proj μ)) atTop (𝓝 (proj μ U)) at h1
    simp_rw [hi] at h1
    exact tendsto_nhds_unique h1 h2
  have eqproj : proj μ = proj ν := by
    apply ext_of_generate_finite _ ?_ isPiSystem_isClosed
    · exact hclosed
    · exact hclosed univ isClosed_univ
    · rw [BorelSpace.measurable_eq (α := E), borel_eq_generateFrom_isClosed]
  rw [← hpart μ T hT, eqproj, hpart ν T hT]

/-- For a weak joint limit, vanishing of only the nonresonant Lipschitz
mixed moments proves Haar independence. -/
theorem phaseMixed_lipschitz_limit_independent
    [SecondCountableTopology E] {ι : Type*} {U : Filter ι} [NeBot U]
    (ξs : ι → ProbabilityMeasure (phaseDual R × E))
    (ξ : ProbabilityMeasure (phaseDual R × E))
    (hξ : Tendsto ξs U (𝓝 ξ))
    (hzero : ∀ a : A, a ∉ R → ∀ g : E →ᵇ ℝ, (∃ L, LipschitzWith L g) →
      Tendsto (fun i => ∫ z, g z.2 • phaseTest R a z.1 ∂(ξs i).val) U (𝓝 0)) :
    ξ.val = (phaseHaar R).prod (ξ.val.map Prod.snd) := by
  have : IsProbabilityMeasure ξ.val := ξ.prop
  have : IsProbabilityMeasure (ξ.val.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  exact phaseMixed_lipschitz_measure_ext R _ _ (fun a g hg =>
    phaseMixed_limit_moment R ξs ξ hξ a g (fun ha => hzero a ha g hg))

#print axioms phaseMixed_lipschitz_limit_independent

#print axioms phaseMixed_lipschitz_measure_ext
end Green17.PhaseHaar
