module
public import Green17.CountableMarkedObservations
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Measure.Prod

public section
open MeasureTheory Set
open scoped Topology
namespace Green17.CharacteristicRefinement

@[expose] def finiteObservation {K E : Type*} (s : Finset K) :
    (K → E) → (s → E) := fun x j => x j.val

theorem measurable_finiteObservation {K E : Type*} [MeasurableSpace E] (s : Finset K) :
    Measurable (finiteObservation (E := E) s) :=
  Measurable.of_eval fun j => measurable_pi_apply j.val

theorem continuous_finiteObservation {K E : Type*} [TopologicalSpace E] (s : Finset K) :
    Continuous (finiteObservation (E := E) s) :=
  continuous_pi fun j => continuous_apply j.val

/-- Finite-dimensional restrictions determine a full product law. -/
theorem countableObservation_measure_ext {K E : Type*} [MeasurableSpace E]
    (μ ν : Measure (K → E)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s : Finset K, μ.map (finiteObservation s) = ν.map (finiteObservation s)) : μ = ν := by
  classical
  have hUniv : μ Set.univ = ν Set.univ := by
    have H := congrArg (fun (p : Measure ((∅ : Finset K) → E)) => p Set.univ) (h ∅)
    simpa only [Measure.map_apply (measurable_finiteObservation _) MeasurableSet.univ,
      Set.preimage_univ] using H
  refine ext_of_generate_finite (measurableCylinders (fun _ : K => E))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ hUniv
  intro A hA
  obtain ⟨s,C,hC,rfl⟩ := (mem_measurableCylinders A).mp hA
  change μ ((finiteObservation s) ⁻¹' C) = ν ((finiteObservation s) ⁻¹' C)
  rw [← Measure.map_apply (measurable_finiteObservation _) hC,h s,
    Measure.map_apply (measurable_finiteObservation _) hC]

/-- The base need not be totally disconnected: retaining it in all the finite
observations still determines the full marked or phase law. -/
theorem baseCountableObservation_measure_ext {K B E : Type*} [MeasurableSpace B] [MeasurableSpace E]
    (μ ν : Measure (B × (K → E))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s : Finset K, μ.map (Prod.map id (finiteObservation s)) =
      ν.map (Prod.map id (finiteObservation s))) : μ = ν := by
  apply Measure.ext_prod
  intro S T hS hT
  let p (ρ : Measure (B × (K → E))) := (ρ.restrict (Prod.fst ⁻¹' S)).map Prod.snd
  have hp (ρ : Measure (B × (K → E))) [IsFiniteMeasure ρ] : IsFiniteMeasure (p ρ) := by
    unfold p
    infer_instance
  have hEq : p μ = p ν := by
    apply countableObservation_measure_ext
    intro s
    apply Measure.ext
    intro A hA
    let Q := Prod.map (id : B → B) (finiteObservation (E := E) s)
    have hQ : Measurable Q := measurable_id.prodMap (measurable_finiteObservation s)
    have H (ρ : Measure (B × (K → E))) :
        ((p ρ).map (finiteObservation s)) A = (ρ.map Q) (S ×ˢ A) := by
      rw [Measure.map_apply (measurable_finiteObservation s) hA,
        Measure.map_apply measurable_snd ((measurable_finiteObservation s) hA),
        Measure.restrict_apply (measurable_snd ((measurable_finiteObservation s) hA)),
        Measure.map_apply hQ (hS.prod hA)]
      congr 1
      ext x
      exact and_comm
    rw [H μ,H ν,h s]
  have H (ρ : Measure (B × (K → E))) : p ρ T = ρ (S ×ˢ T) := by
    rw [Measure.map_apply measurable_snd hT,Measure.restrict_apply (measurable_snd hT)]
    congr 1
    ext x
    exact and_comm
  rw [← H μ,← H ν,hEq]

#print axioms baseCountableObservation_measure_ext
end Green17.CharacteristicRefinement
