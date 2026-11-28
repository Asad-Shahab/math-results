module
public import Green17.CommonHaarTranslate

/-! Independent shifts preserve the null sets of any common law equivalent
to Haar. -/
public section
open MeasureTheory Set
namespace Green17.PrefixHitting

theorem map_common_add_ac_reference {A G : Type*}
    [MeasurableSpace A] [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    (ν : Measure A) [IsProbabilityMeasure ν]
    (μ γ : Measure G) [SigmaFinite μ] [IsProbabilityMeasure γ] [μ.IsAddLeftInvariant]
    (T : A → G) (hT : Measurable T) (h₁ : γ ≪ μ) (h₂ : μ ≪ γ) :
    (ν.prod γ).map (fun q => T q.1 + q.2) ≪ μ ∧
      μ ≪ (ν.prod γ).map (fun q => T q.1 + q.2) := by
  have h : Measurable (fun q : A × G => T q.1 + q.2) :=
    (hT.comp measurable_fst).add measurable_snd
  have hm := map_add_prod_leftInvariant ν μ T hT
  have h₁' := (Measure.AbsolutelyContinuous.rfl.prod h₁ : ν.prod γ ≪ ν.prod μ).map h
  have h₂' := (Measure.AbsolutelyContinuous.rfl.prod h₂ : ν.prod μ ≪ ν.prod γ).map h
  rw [hm] at h₁' h₂'
  exact ⟨h₁',h₂'⟩

#print axioms map_common_add_ac_reference
end Green17.PrefixHitting
