module
public import Green17.PhaseHaarLimit
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

/-! Mixed circle-character moments and bounded continuous tests determine the
full joint law, without any moment-determinacy assumption on the other factor. -/
public section
open MeasureTheory Filter BoundedContinuousFunction
open scoped Topology ENNReal
namespace Green17.PhaseHaar

variable {A E : Type*} [AddCommGroup A] [Countable A]
variable [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [HasOuterApproxClosed E]
variable (R : AddSubgroup A)

omit [Countable A] [HasOuterApproxClosed E] in
private theorem weighted_phase_integral {L : Type*} [RCLike L]
    (μ : Measure (phaseDual R × E)) (g : E →ᵇ ℝ) (hg : ∀ x, 0 ≤ g x)
    (f : phaseDual R →ᵇ L) :
    (∫ x, f x ∂((μ.withDensity (fun z => ENNReal.ofReal (g z.2))).map Prod.fst)) =
      ∫ z, (g z.2) • f z.1 ∂μ := by
  rw [integral_map measurable_fst.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  have hm : Measurable (fun z : phaseDual R × E => ENNReal.ofReal (g z.2)) :=
    (g.continuous.measurable.comp measurable_snd).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp [ENNReal.toReal_ofReal (hg z.2)]

omit [HasOuterApproxClosed E] in
theorem phaseWeighted_measure_ext
    (μ ν : Measure (phaseDual R × E)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (g : E →ᵇ ℝ) (hg : ∀ x, 0 ≤ g x)
    (h : ∀ a : A, (∫ z, g z.2 • phaseTest R a z.1 ∂μ) =
        ∫ z, g z.2 • phaseTest R a z.1 ∂ν) :
    (μ.withDensity (fun z => ENNReal.ofReal (g z.2))).map Prod.fst =
      (ν.withDensity (fun z => ENNReal.ofReal (g z.2))).map Prod.fst := by
  let m (ρ : Measure (phaseDual R × E)) :=
    (ρ.withDensity (fun z => ENNReal.ofReal (g z.2))).map Prod.fst
  have fin (ρ : Measure (phaseDual R × E)) [IsFiniteMeasure ρ] :
      IsFiniteMeasure (m ρ) := by
    have hi : Integrable (fun z : phaseDual R × E => g z.2) ρ :=
      (g.compContinuous ⟨Prod.snd, continuous_snd⟩).integrable ρ
    have : IsFiniteMeasure (ρ.withDensity (fun z => ENNReal.ofReal (g z.2))) :=
      isFiniteMeasure_withDensity_ofReal hi.2
    exact ⟨by dsimp only [m]; rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ];
              exact measure_lt_top _ _⟩
  have : IsFiniteMeasure (m μ) := fin μ
  have : IsFiniteMeasure (m ν) := fin ν
  change m μ = m ν
  apply phaseDual_measure_ext R
  intro a
  simp only [m,← phaseTest_apply R a]
  rw [weighted_phase_integral R μ g hg,weighted_phase_integral R ν g hg]
  exact h a

theorem phaseMixed_measure_ext [HasOuterApproxClosed (phaseDual R)]
    (μ ν : Measure (phaseDual R × E)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (a : A) (g : E →ᵇ ℝ),
      (∫ z, g z.2 • phaseTest R a z.1 ∂μ) =
        ∫ z, g z.2 • phaseTest R a z.1 ∂ν) : μ = ν := by
  have hpos (g : E →ᵇ ℝ) (hg : ∀ x, 0 ≤ g x) (f : phaseDual R →ᵇ ℝ) :
      (∫ z, g z.2 * f z.1 ∂μ) = ∫ z, g z.2 * f z.1 ∂ν := by
    have hmap := phaseWeighted_measure_ext R μ ν g hg (fun a => h a g)
    have h' := congrArg (fun ρ => ∫ x, f x ∂ρ) hmap
    change (∫ x, f x ∂((μ.withDensity (fun z => ENNReal.ofReal (g z.2))).map Prod.fst)) =
      ∫ x, f x ∂((ν.withDensity (fun z => ENNReal.ofReal (g z.2))).map Prod.fst) at h'
    rw [weighted_phase_integral R μ g hg,weighted_phase_integral R ν g hg] at h'
    exact h'
  apply Measure.ext_of_integral_mul_boundedContinuousFunction
  intro f g
  let c := BoundedContinuousFunction.const E ‖g‖
  have hc : ∀ x, 0 ≤ c x := fun _ => by change 0 ≤ ‖g‖; exact norm_nonneg _
  have hgc : ∀ x, 0 ≤ (g+c) x := fun x => by
    change 0 ≤ g x + ‖g‖
    linarith [neg_norm_le_apply g x]
  have he (ρ : Measure (phaseDual R × E)) [IsFiniteMeasure ρ] :
      (∫ z, (g+c) z.2 * f z.1 ∂ρ) =
      (∫ z, g z.2 * f z.1 ∂ρ) + (∫ z, c z.2 * f z.1 ∂ρ) := by
    simp only [BoundedContinuousFunction.add_apply,add_mul]
    have hi (w : E →ᵇ ℝ) : Integrable (fun z : phaseDual R × E => w z.2 * f z.1) ρ :=
      ((w.compContinuous ⟨Prod.snd,continuous_snd⟩) *
        (f.compContinuous ⟨Prod.fst,continuous_fst⟩)).integrable ρ
    exact integral_add (hi g) (hi c)
  have h1 := hpos (g+c) hgc f
  rw [he μ,he ν,hpos c hc f,add_right_cancel_iff] at h1
  simpa only [mul_comm] using h1

set_option backward.isDefEq.respectTransparency false in
omit [HasOuterApproxClosed E] in
/-- The mixed moment of one test factors in the limit. -/
theorem phaseMixed_limit_moment
    [SecondCountableTopology E] {ι : Type*} {U : Filter ι} [NeBot U]
    (ξs : ι → ProbabilityMeasure (phaseDual R × E))
    (ξ : ProbabilityMeasure (phaseDual R × E))
    (hξ : Tendsto ξs U (𝓝 ξ))
    (a : A) (g : E →ᵇ ℝ)
    (hzero : a ∉ R →
      Tendsto (fun i => ∫ z, g z.2 • phaseTest R a z.1 ∂(ξs i).val) U (𝓝 0)) :
    (∫ z, g z.2 • phaseTest R a z.1 ∂ξ.val) =
    ∫ z, g z.2 • phaseTest R a z.1 ∂((phaseHaar R).prod (ξ.val.map Prod.snd)) := by
  have : IsProbabilityMeasure ξ.val := ξ.prop
  have : IsProbabilityMeasure (ξ.val.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have he :
      (∫ z, g z.2 • phaseTest R a z.1 ∂((phaseHaar R).prod (ξ.val.map Prod.snd))) =
      (∫ v, phaseTest R a v ∂(phaseHaar R)) * (∫ z, (g z.2 : ℂ) ∂ξ.val) := by
    simp_rw [Complex.real_smul, mul_comm ((g _) : ℂ)]
    rw [integral_prod_mul (fun v => phaseTest R a v) (fun y => (g y : ℂ))]
    rw [integral_map measurable_snd.aemeasurable]
    exact ((Complex.continuous_ofReal.comp g.continuous).measurable).aestronglyMeasurable
  rw [he]
  simp only [phaseTest_apply,phaseHaar_moment]
  by_cases ha : a ∈ R
  · simp only [ite_eq_left ha,one_mul]
    have hp (p : phaseDual R) : p.val a = 0 := p.property.2 a ha
    simp [hp,Complex.real_smul]
  · simp only [ite_eq_right ha,zero_mul]
    let G : (phaseDual R × E) →ᵇ ℂ :=
      (g.comp Complex.ofReal RCLike.lipschitzWith_ofReal).compContinuous ⟨Prod.snd,continuous_snd⟩ *
        (phaseTest R a).compContinuous ⟨Prod.fst,continuous_fst⟩
    have hG := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hξ G
    have hg (z : phaseDual R × E) : G z = g z.2 • phaseTest R a z.1 := by
      simp [G,Complex.real_smul]
    simp only [hg] at hG
    have hh := tendsto_nhds_unique hG (hzero ha)
    calc
      _ = (∫ (z : phaseDual R × E), (g z.2) • phaseTest R a z.1 ∂ξ.val) :=
        integral_congr_ae (Eventually.of_forall fun z =>
          congrArg (fun w : ℂ => (g z.2) • w) (phaseTest_apply R a z.1).symm)
      _ = 0 := hh

set_option backward.isDefEq.respectTransparency false in
/-- Any weak joint limit is the product of Haar and its other marginal once
nonresonant mixed character moments vanish. -/
theorem phaseMixed_limit_independent [HasOuterApproxClosed (phaseDual R)]
    [SecondCountableTopology E] {ι : Type*} {U : Filter ι} [NeBot U]
    (ξs : ι → ProbabilityMeasure (phaseDual R × E))
    (ξ : ProbabilityMeasure (phaseDual R × E))
    (hξ : Tendsto ξs U (𝓝 ξ))
    (hzero : ∀ a : A, a ∉ R → ∀ g : E →ᵇ ℝ,
      Tendsto (fun i => ∫ z, g z.2 • phaseTest R a z.1 ∂(ξs i).val) U (𝓝 0)) :
    ξ.val = (phaseHaar R).prod (ξ.val.map Prod.snd) := by
  have : IsProbabilityMeasure ξ.val := ξ.prop
  have : IsProbabilityMeasure (ξ.val.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  exact phaseMixed_measure_ext R _ _ (fun a g => phaseMixed_limit_moment R ξs ξ hξ a g
    (fun ha => hzero a ha g))

#print axioms phaseMixed_limit_independent

#print axioms phaseMixed_measure_ext
end Green17.PhaseHaar
