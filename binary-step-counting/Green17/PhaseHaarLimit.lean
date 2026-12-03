module
public import Green17.PhaseHaarLaw
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Compactness and character uniqueness identify the actual phase limit
along an ultrafilter from the limiting resonance table. -/
public section
open MeasureTheory Filter BoundedContinuousFunction
open scoped Topology
namespace Green17.PhaseHaar

variable {A : Type*} [AddCommGroup A] [Countable A]

@[expose] noncomputable def phaseProbability (R : AddSubgroup A) :
    ProbabilityMeasure (phaseDual R) :=
  ⟨phaseHaar R,inferInstance⟩

@[expose] noncomputable def phaseTest (R : AddSubgroup A) (a : A) :
    phaseDual R →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun p => AddCircle.toCircle (p.val a),
      continuous_subtype_val.comp (continuous_evalPhase R a)⟩

omit [Countable A] in
@[simp] theorem phaseTest_apply (R : AddSubgroup A) (a : A) (p : phaseDual R) :
    phaseTest R a p = (AddCircle.toCircle (p.val a) : ℂ) := rfl

theorem tendsto_phaseHaar_of_resonance_moments {ι : Type*} (U : Ultrafilter ι)
    (R : AddSubgroup A) (ν : ι → ProbabilityMeasure (phaseDual R))
    (h : ∀ a : A, Tendsto (fun i => ∫ p, (AddCircle.toCircle (p.val a) : ℂ) ∂(ν i).val)
      (U : Filter ι) (𝓝 (@ite ℂ (a ∈ R) (Classical.propDecidable _) 1 0))) :
    Tendsto ν (U : Filter ι) (𝓝 (phaseProbability R)) := by
  let p := (U.map ν).lim
  have hp : Tendsto ν (U : Filter ι) (𝓝 p) := (U.map ν).le_nhds_lim
  have : IsProbabilityMeasure p.val := p.prop
  have he : p = phaseProbability R := by
    apply Subtype.ext
    apply eq_phaseHaar_of_moments R
    intro a
    have hj := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
      hp (phaseTest R a)
    simp only [phaseTest_apply] at hj
    exact tendsto_nhds_unique hj (h a)
  rw [← he]
  exact hp

#print axioms tendsto_phaseHaar_of_resonance_moments
end Green17.PhaseHaar
