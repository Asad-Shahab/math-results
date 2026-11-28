module
public import Green17.PhaseLipschitzUniqueness
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.Prod

/-! All finite cylinder marginals determine the joint phase-and-feature law. -/
public section
open MeasureTheory Set
namespace Green17.PhaseHaar

/-- Equality of measures after all finite feature projections implies equality on
the full product sigma-algebra, with the phase coordinate retained throughout. -/
theorem measure_ext_finite_feature_projections {A ι : Type*} {E : ι → Type*}
    [MeasurableSpace A] [∀ i, MeasurableSpace (E i)]
    (μ ν : Measure (A × ((i : ι) → E i))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s : Finset ι, μ.map (Prod.map id s.restrict) = ν.map (Prod.map id s.restrict)) :
    μ = ν := by
  apply Measure.ext_prod
  intro S T hS hT
  let proj (ρ : Measure (A × ((i : ι) → E i))) :=
    (ρ.restrict (Prod.fst ⁻¹' S)).map Prod.snd
  have hpart (ρ : Measure (A × ((i : ι) → E i))) (U : Set ((i : ι) → E i))
      (hU : MeasurableSet U) : proj ρ U = ρ (S ×ˢ U) := by
    rw [show proj ρ = (ρ.restrict (Prod.fst ⁻¹' S)).map Prod.snd from rfl,
      Measure.map_apply measurable_snd hU,Measure.restrict_apply (measurable_snd hU)]
    congr 1
    ext z
    simp [and_comm]
  have fin (ρ : Measure (A × ((i : ι) → E i))) [IsFiniteMeasure ρ] : IsFiniteMeasure (proj ρ) :=
    ⟨by rw [hpart ρ univ MeasurableSet.univ]; exact measure_lt_top _ _⟩
  have : IsFiniteMeasure (proj μ) := fin μ
  have : IsFiniteMeasure (proj ν) := fin ν
  have hC (U : Set ((i : ι) → E i)) (hU : U ∈ measurableCylinders E) :
      proj μ U = proj ν U := by
    obtain ⟨s,B,hB,rfl⟩ := (mem_measurableCylinders U).mp hU
    have hs : Measurable (s.restrict : ((i : ι) → E i) → ((i : s) → E i)) :=
      measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val)
    have hmap : Measurable (Prod.map (@id A) (s.restrict (π := E))) :=
      measurable_id.prodMap hs
    have hpre : (Prod.map (@id A) (s.restrict (π := E))) ⁻¹' (S ×ˢ B) = S ×ˢ cylinder s B := by
      ext z
      rfl
    have hh := congrArg (fun ρ : Measure (A × ((i : s) → E i)) => ρ (S ×ˢ B)) (h s)
    rw [Measure.map_apply hmap (hS.prod hB),Measure.map_apply hmap (hS.prod hB),hpre] at hh
    rw [hpart μ (cylinder s B) hB.cylinder,hpart ν (cylinder s B) hB.cylinder]
    exact hh
  have eqproj : proj μ = proj ν := by
    apply ext_of_generate_finite _ ?_ (isPiSystem_measurableCylinders (α := E))
    · exact hC
    · exact hC univ (by
        rw [mem_measurableCylinders]
        exact ⟨∅,univ,MeasurableSet.univ,rfl⟩)
    · exact (generateFrom_measurableCylinders (α := E)).symm
  rw [← hpart μ T hT, eqproj, hpart ν T hT]

/-- If the joint law of phase and each finite collection of features is the
product with a fixed phase law, it is the product with the whole feature law. -/
theorem phase_independent_of_finite_feature_projections
    {A ι : Type*} {E : ι → Type*} [MeasurableSpace A] [∀ i, MeasurableSpace (E i)]
    (χ : Measure A) (ξ : Measure (A × ((i : ι) → E i)))
    [IsFiniteMeasure χ] [IsFiniteMeasure ξ]
    (h : ∀ s : Finset ι, ξ.map (Prod.map id s.restrict) =
      χ.prod ((ξ.map Prod.snd).map s.restrict)) :
    ξ = χ.prod (ξ.map Prod.snd) := by
  have : IsFiniteMeasure (ξ.map Prod.snd) :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ,Set.preimage_univ];
          exact measure_lt_top _ _⟩
  apply measure_ext_finite_feature_projections
  intro s
  have hs : Measurable (s.restrict : ((i : ι) → E i) → ((i : s) → E i)) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val)
  rw [h s]
  simpa only [Measure.map_id] using
    (Measure.map_prod_map χ (ξ.map Prod.snd) measurable_id hs)

#print axioms phase_independent_of_finite_feature_projections
end Green17.PhaseHaar
