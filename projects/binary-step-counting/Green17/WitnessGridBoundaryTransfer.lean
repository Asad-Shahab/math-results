module
public import Green17.CharacteristicWitnessTables

public section
open Filter Set MeasureTheory
open scoped Topology
namespace Green17.CharacteristicRefinement

/-- A coordinate of a common observation law inherits the exact null boundaries
recorded by the grid selection. The two scalar probability limits agree
even though their surrounding observations (or marks) can differ. -/
theorem WitnessGridLimit.boundary_of_joint
    {ι Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {l : Filter ι} [l.NeBot] {X : ι → Type*} [∀ i, Fintype (X i)]
    {w : ∀ i, X i → ℝ} {hw : ∀ i x, 0 ≤ w i x} {hw1 : ∀ i, ∑ x, w i x = 1}
    {V : ∀ i, X i → ℂ} {M o₁ o₂ q : ℝ}
    (hGrid : WitnessGridLimit (l := l) w hw hw1 V M o₁ o₂ q)
    (A : ∀ i, X i → Ω) (μ : ProbabilityMeasure Ω)
    (hμ : Tendsto (fun i => empiricalProbability (w i) (hw i) (hw1 i) (A i)) l (𝓝 μ))
    (g : Ω → ℂ) (hg : Continuous g) (hgV : ∀ᶠ i in l, g ∘ A i = V i) :
    ((μ : Measure Ω) ((fun x => ‖g x‖) ⁻¹' {M}) = 0) ∧
    (∀ j : ℤ, (μ : Measure Ω) ((Complex.re ∘ g) ⁻¹' {o₁+(j : ℝ)*q}) = 0) ∧
    (∀ j : ℤ, (μ : Measure Ω) ((Complex.im ∘ g) ⁻¹' {o₂+(j : ℝ)*q}) = 0) := by
  obtain ⟨ζ,hζ,hBoundary⟩ := hGrid
  have H := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ μ hμ hg
  have h' : Tendsto (fun i => empiricalProbability (w i) (hw i) (hw1 i) (V i)) l (𝓝 (μ.map g)) := by
    apply H.congr'
    filter_upwards [hgV] with i hi
    rw [empiricalProbability_map _ _ _ _ g hg.measurable,hi]
  have he : μ.map g = ζ := tendsto_nhds_unique h' hζ
  rw [← he] at hBoundary
  obtain ⟨hn,hr,hi⟩ := hBoundary
  simp only [ProbabilityMeasure.toMeasure_map] at hn hr hi
  rw [Measure.map_apply hg.measurable (continuous_norm.measurable (measurableSet_singleton _))] at hn
  refine ⟨hn,fun j => ?_,fun j => ?_⟩
  · have H := hr j
    rw [Measure.map_apply hg.measurable (Complex.continuous_re.measurable (measurableSet_singleton _))] at H
    exact H
  · have H := hi j
    rw [Measure.map_apply hg.measurable (Complex.continuous_im.measurable (measurableSet_singleton _))] at H
    exact H

#print axioms WitnessGridLimit.boundary_of_joint
end Green17.CharacteristicRefinement
