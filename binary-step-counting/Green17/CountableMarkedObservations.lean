module
public import Green17.CountableComplexTightness

public section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Green17.CharacteristicRefinement

@[expose] noncomputable def cappedComplexObservation {K I : Type*} {Y : I → Type*} [∀ i, Fintype (Y i)]
    (w : ∀ i, Y i → ℝ) (V : K → ∀ i, Y i → ℂ) (j : K) (i : I) (x : Y i) : ℂ :=
  if CharacteristicQuantization.energy (w i) (V j i) ≤ 1 then V j i x else 0

theorem cappedComplexObservation_energy {K I : Type*} {Y : I → Type*} [∀ i, Fintype (Y i)]
    (w : ∀ i, Y i → ℝ) (V : K → ∀ i, Y i → ℂ) (j : K) (i : I) :
    CharacteristicQuantization.energy (w i) (cappedComplexObservation w V j i) ≤ 1 := by
  classical
  by_cases h : CharacteristicQuantization.energy (w i) (V j i) ≤ 1
  · have he : cappedComplexObservation w V j i = V j i := by funext x; simp [cappedComplexObservation,h]
    rwa [he]
  · have he : cappedComplexObservation w V j i = fun _ => 0 := by funext x; simp [cappedComplexObservation,h]
    rw [he]
    simp [CharacteristicQuantization.energy]

theorem cappedComplexObservation_eventually_eq {K I : Type*} {Y : I → Type*} [∀ i, Fintype (Y i)]
    {l : Filter I} (w : ∀ i, Y i → ℝ) (V : K → ∀ i, Y i → ℂ) (j : K)
    (h : ∀ᶠ i in l, CharacteristicQuantization.energy (w i) (V j i) ≤ 1) :
    ∀ᶠ i in l, cappedComplexObservation w V j i = V j i := by
  filter_upwards [h] with i hi
  funext x
  simp [cappedComplexObservation,hi]

/-- A countable weak marked limit is available by capping separately in each
coordinate. Any fixed finite list of coordinates of this limit also receives
the original, uncapped empirical laws along the same ultrafilter. -/
theorem exists_countable_capped_complex_observation_law {I K B : Type*} [Encodable K]
    {Y : I → Type*} [∀ i, Fintype (Y i)]
    [TopologicalSpace B] [CompactSpace B] [T2Space B] [SecondCountableTopology B]
    [MeasurableSpace B] [BorelSpace B]
    (U : Ultrafilter I)
    (w : ∀ i, Y i → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (phaseMark : ∀ i, Y i → B) (V : K → ∀ i, Y i → ℂ) :
    ∃ ν : ProbabilityMeasure (B × (K → ℂ)),
      Tendsto (fun i => empiricalProbability (w i) (hw i) (hw1 i)
        (fun x => (phaseMark i x,fun j => cappedComplexObservation w V j i x)))
        (U : Filter I) (𝓝 ν) := by
  let F (i : I) (x : Y i) : B × (K → ℂ) :=
    (phaseMark i x,fun j => cappedComplexObservation w V j i x)
  let P (i : I) := empiricalProbability (w i) (hw i) (hw1 i) (F i)
  apply exists_tight_probability_ultralimit U P
  apply tight_compact_prod_countable
  intro j
  let π : B × (K → ℂ) → ℂ := fun x => x.2 j
  have hp : Measurable π := (measurable_pi_apply j).comp measurable_snd
  have h (i : I) : ((P i : Measure (B × (K → ℂ))).map π) =
      (empiricalProbability (w i) (hw i) (hw1 i) (cappedComplexObservation w V j i) : Measure ℂ) :=
    congrArg ProbabilityMeasure.toMeasure (empiricalProbability_map _ _ _ (F i) π hp)
  change IsTightMeasureSet (Set.range fun i => ((P i : Measure (B × (K → ℂ))).map π))
  rw [show (fun i => ((P i : Measure (B × (K → ℂ))).map π)) =
    (fun i => (empiricalProbability (w i) (hw i) (hw1 i) (cappedComplexObservation w V j i) : Measure ℂ)) from funext h]
  exact isTight_empirical_complex_of_energy w hw hw1 _ (cappedComplexObservation_energy w V j)

theorem cappedComplexObservation_finite_eventually_eq {K I : Type*} {Y : I → Type*}
    [∀ i, Fintype (Y i)] {l : Filter I} (w : ∀ i, Y i → ℝ) (V : K → ∀ i, Y i → ℂ)
    (s : Finset K) (h : ∀ j ∈ s, ∀ᶠ i in l, CharacteristicQuantization.energy (w i) (V j i) ≤ 1) :
    ∀ᶠ i in l, ∀ x, (fun j : s => cappedComplexObservation w V j.val i x) =
      (fun j : s => V j.val i x) := by
  have H : ∀ᶠ i in l, ∀ j ∈ s, cappedComplexObservation w V j i = V j i :=
    (Filter.eventually_all_finset s).2 (fun j hj => cappedComplexObservation_eventually_eq w V j (h j hj))
  filter_upwards [H] with i hi x
  funext j
  exact congrFun (hi j.val j.property) x

#print axioms exists_countable_capped_complex_observation_law
#print axioms cappedComplexObservation_finite_eventually_eq
end Green17.CharacteristicRefinement
