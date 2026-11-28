module
public import Green17.PhaseCompactDual
public import Green17.CommonHaarTranslate
public import Green17.NeighborhoodSupport
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Probability Haar law on every compact phase annihilator, characterized
by the exact resonance table. -/
public section
open MeasureTheory Set TopologicalSpace
namespace Green17.PhaseHaar

variable {A : Type*} [AddCommGroup A] [Countable A]

instance phaseDual_measurable (R : AddSubgroup A) : MeasurableSpace (phaseDual R) :=
  borel (phaseDual R)

instance phaseDual_borel (R : AddSubgroup A) : BorelSpace (phaseDual R) := ⟨rfl⟩

variable (R : AddSubgroup A)

/-- The whole compact Hausdorff group fixes the normalization. -/
@[expose] def dualFullCompact : PositiveCompacts (phaseDual R) :=
  ⟨⟨univ,isCompact_univ⟩,by simp⟩

@[expose] noncomputable def phaseHaar : Measure (phaseDual R) :=
  Measure.addHaarMeasure (dualFullCompact R)

instance phaseHaar_prob : IsProbabilityMeasure (phaseHaar R) := by
  refine ⟨?_⟩
  exact Measure.addHaarMeasure_self (K₀ := dualFullCompact R)

instance phaseHaar_invariant : (phaseHaar R).IsAddLeftInvariant := by
  unfold phaseHaar
  infer_instance

instance phaseHaar_isHaar : (phaseHaar R).IsAddHaarMeasure := by
  unfold phaseHaar
  infer_instance

omit [Countable A] in
theorem phaseHaar_charges_zero : PrefixHitting.chargesNeighborhoods (phaseHaar R) 0 :=
  PrefixHitting.chargesNeighborhoods_of_openPos _ _

theorem phaseHaar_moment (a : A) :
    (∫ p, (AddCircle.toCircle (p.val a) : ℂ) ∂(phaseHaar R)) =
      @ite ℂ (a ∈ R) (Classical.propDecidable _) 1 0 :=
  phaseDual_haar_moment R _ a

theorem eq_phaseHaar_of_moments (μ : Measure (phaseDual R)) [IsFiniteMeasure μ]
    (h : ∀ a : A, (∫ p, (AddCircle.toCircle (p.val a) : ℂ) ∂μ) =
      @ite ℂ (a ∈ R) (Classical.propDecidable _) 1 0) : μ = phaseHaar R :=
  phaseDual_measure_ext R (fun a => (h a).trans (phaseHaar_moment R a).symm)

theorem map_pullbackPhase_haar {B : Type*} [AddCommGroup B] [Countable B]
    (S : AddSubgroup B) (f : A →+ B) (hf : ∀ r ∈ R, f r ∈ S)
    (hpre : ∀ a, f a ∈ S ↔ a ∈ R) :
    (phaseHaar S).map (pullbackPhase R S f hf) = phaseHaar R := by
  have hm := (continuous_pullbackPhase R S f hf).measurable
  have : IsProbabilityMeasure ((phaseHaar S).map (pullbackPhase R S f hf)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  apply eq_phaseHaar_of_moments
  intro a
  have hg : Measurable (fun p : phaseDual R => (AddCircle.toCircle (p.val a) : ℂ)) :=
    (continuous_subtype_val.comp (continuous_evalPhase R a)).measurable
  rw [integral_map hm.aemeasurable hg.aestronglyMeasurable]
  change (∫ p, (AddCircle.toCircle (p.val (f a)) : ℂ) ∂(phaseHaar S)) = _
  rw [phaseHaar_moment]
  by_cases ha : a ∈ R
  · simp only [ite_eq_left ha,ite_eq_left ((hpre a).mpr ha)]
  · simp only [ite_eq_right ha,ite_eq_right ((hpre a).not.mpr ha)]

#print axioms eq_phaseHaar_of_moments
#print axioms map_pullbackPhase_haar
end Green17.PhaseHaar
