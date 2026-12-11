module
public import Green17.ConditionalHeadL2
public import Mathlib.MeasureTheory.Integral.Prod

public section
open MeasureTheory Filter
namespace Green17.PhaseHaar

variable {Ω X Y : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (α : Measure X) [IsProbabilityMeasure α]
variable (β : Measure Y) [IsProbabilityMeasure β]
variable (r : Ω → X × Y) (hr : MeasurePreserving r μ (α.prod β))

@[expose] def headReadSpace : MeasurableSpace Ω :=
  MeasurableSpace.comap (Prod.fst ∘ r) inferInstance

include hr in
theorem headReadSpace_le : headReadSpace r ≤ mΩ := (measurable_fst.comp hr.measurable).comap_le

include hr in
/-- Conditional expectation given the head of a genuine product read is
integration over the independent tail, even on a larger original space. -/
theorem condExp_productRead (f : X × Y → ℝ) (hf : StronglyMeasurable f)
    (hFi : Integrable f (α.prod β)) :
    μ[f ∘ r | headReadSpace r] =ᵐ[μ] fun ω => ∫ y, f ((r ω).1,y) ∂β := by
  let g (x : X) := ∫ y, f (x,y) ∂β
  let H : Ω → X := Prod.fst ∘ r
  have hH : MeasurePreserving H μ α := (measurePreserving_fst (μ := α) (ν := β)).comp hr
  have hg : StronglyMeasurable g := hf.integral_prod_right'
  have hgi : Integrable g α := hFi.integral_prod_left
  have hG : Integrable (g ∘ H) μ :=
    (integrable_map_measure hg.aestronglyMeasurable hH.aemeasurable).mp (hH.map_eq.symm ▸ hgi)
  have hF : Integrable (f ∘ r) μ :=
    (integrable_map_measure hf.aestronglyMeasurable hr.aemeasurable).mp (hr.map_eq.symm ▸ hFi)
  apply EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (headReadSpace_le μ α β r hr) hF
    (fun _ _ _ => hG.integrableOn) ?_ ?_
  · intro s hs _
    obtain ⟨t,ht,rfl⟩ := hs
    have hm (v : Ω → ℝ) : (∫ x in H ⁻¹' t, v x ∂μ) =
        ∫ x, (H ⁻¹' t).indicator v x ∂μ :=
      (integral_indicator ((measurable_fst.comp hr.measurable) ht)).symm
    rw [hm,hm]
    have hleft : (H ⁻¹' t).indicator (g ∘ H) = (t.indicator g) ∘ H := by
      funext x
      by_cases hx : (r x).1 ∈ t <;> simp [Function.comp_apply,H,hx,Set.indicator_of_mem,Set.indicator_of_notMem]
    have hright : (H ⁻¹' t).indicator (f ∘ r) = ((Prod.fst ⁻¹' t).indicator f) ∘ r := by
      funext x
      by_cases hx : (r x).1 ∈ t <;> simp [Function.comp_apply,H,hx,Set.indicator_of_mem,Set.indicator_of_notMem]
    change (∫ x, (H ⁻¹' t).indicator (g ∘ H) x ∂μ) =
      (∫ x, (H ⁻¹' t).indicator (f ∘ r) x ∂μ)
    rw [hleft,hright]
    simp only [Function.comp_apply]
    rw [← integral_map hH.aemeasurable (hg.indicator ht).aestronglyMeasurable,
      ← integral_map hr.aemeasurable (hf.indicator (measurable_fst ht)).aestronglyMeasurable,
      hH.map_eq,hr.map_eq]
    rw [integral_prod _ (hFi.indicator (measurable_fst ht))]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ t
    · simp [g,hx]
    · simp [hx]
  · have hHm : Measurable[headReadSpace r, _] H := Measurable.of_comap_le le_rfl
    exact (hg.comp_measurable hHm).aestronglyMeasurable

#print axioms condExp_productRead
end Green17.PhaseHaar
