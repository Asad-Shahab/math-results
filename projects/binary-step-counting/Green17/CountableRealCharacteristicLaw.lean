module
public import Green17.FiniteObservationMeasureExtension
public import Green17.EncodedComplexWitnesses
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction

public section
open MeasureTheory ProbabilityTheory Filter WithLp
open scoped Topology BigOperators
namespace Green17.CharacteristicRefinement
open Green17

/-- Linear characteristic tests on finite coordinate sets determine the joint
law; the coordinates themselves need not have determined moments. -/
theorem countableRealLaw_eq_of_characteristic {K : Type*}
    (μ ν : Measure (K → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (s : Finset K) (β : s → ℝ),
      (∫ x, smoothPhase 1 (∑ j : s, β j * x j.val) ∂μ) =
        ∫ x, smoothPhase 1 (∑ j : s, β j * x j.val) ∂ν) :
    μ = ν := by
  classical
  apply countableObservation_measure_ext
  intro s
  let Q (x : K → ℝ) : EuclideanSpace ℝ s := toLp 2 (finiteObservation s x)
  let e := MeasurableEquiv.toLp 2 (s → ℝ)
  have hQ : Measurable Q := e.measurable.comp (measurable_finiteObservation s)
  have fm (ρ : Measure (K → ℝ)) [IsFiniteMeasure ρ] : IsFiniteMeasure (ρ.map Q) := inferInstance
  have : IsFiniteMeasure (μ.map Q) := fm μ
  have : IsFiniteMeasure (ν.map Q) := fm ν
  have heq : μ.map Q = ν.map Q := by
    apply Measure.ext_of_charFun
    funext t
    have H (ρ : Measure (K → ℝ)) : charFun (ρ.map Q) t =
        ∫ x, smoothPhase 1 (∑ j : s, t j * x j.val) ∂ρ := by
      rw [charFun_apply, integral_map hQ.aemeasurable (by fun_prop)]
      apply integral_congr_ae
      filter_upwards with x
      simp [Q, finiteObservation, smoothPhase, PiLp.inner_apply, mul_comm]
    rw [H μ,H ν,h s]
  have hh := congrArg (fun p : Measure (EuclideanSpace ℝ s) => p.map e.symm) heq
  simpa only [Measure.map_map e.symm.measurable hQ,show e.symm ∘ Q = finiteObservation s from
    funext fun x => e.symm_apply_apply (finiteObservation s x)] using hh

#print axioms countableRealLaw_eq_of_characteristic
end Green17.CharacteristicRefinement

public section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace Green17.CharacteristicRefinement
open Green17

/-- Identify a countable weak limit by comparison with the explicit
characteristic test limits supplied by the original ternary theorem. -/
theorem countableRealLaw_eq_of_characteristic_tendsto {K I : Type*} [Countable K]
    {l : Filter I} [l.NeBot] (μs : I → ProbabilityMeasure (K → ℝ))
    (μ : ProbabilityMeasure (K → ℝ)) (ν : Measure (K → ℝ)) [IsFiniteMeasure ν]
    (hμ : Tendsto μs l (𝓝 μ))
    (hν : ∀ (s : Finset K) (β : s → ℝ),
      Tendsto (fun i => ∫ x, smoothPhase 1 (∑ j : s, β j * x j.val) ∂(μs i : Measure (K → ℝ)))
        l (𝓝 (∫ x, smoothPhase 1 (∑ j : s, β j * x j.val) ∂ν))) :
    (μ : Measure (K → ℝ)) = ν := by
  apply countableRealLaw_eq_of_characteristic
  intro s β
  let f : (K → ℝ) → ℂ := fun x => smoothPhase 1 (∑ j : s, β j * x j.val)
  have hf : Continuous f := by unfold f smoothPhase; fun_prop
  let g : BoundedContinuousFunction (K → ℝ) ℂ := ⟨⟨f,hf⟩,⟨2,fun x y => by
    rw [dist_eq_norm]
    simpa only [f,smoothPhase_norm,one_add_one_eq_two] using norm_sub_le (f x) (f y)⟩⟩
  have H := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ g
  exact tendsto_nhds_unique H (hν s β)

#print axioms countableRealLaw_eq_of_characteristic_tendsto
end Green17.CharacteristicRefinement
