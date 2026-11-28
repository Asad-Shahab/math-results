module
public import Green17.PrefixHitting
public import Mathlib.MeasureTheory.Integral.Prod

/-! The exact conditional-expectation identity coming from an independent
joint prefix and joint tail. -/
public section
open MeasureTheory Set
namespace Green17
namespace PrefixHitting

@[expose] abbrev fstSigma (P T : Type*) [MeasurableSpace P] : MeasurableSpace (P × T) :=
  MeasurableSpace.comap Prod.fst ‹MeasurableSpace P›

theorem fstSigma_le (P T : Type*) [MeasurableSpace P] [MeasurableSpace T] :
    fstSigma P T ≤ (inferInstance : MeasurableSpace (P × T)) := measurable_fst.comap_le

theorem condExp_prod_fst {P T : Type*} [MeasurableSpace P] [MeasurableSpace T]
    (μ : Measure P) [IsProbabilityMeasure μ] (ν : Measure T) [IsProbabilityMeasure ν]
    (f : P × T → ℝ) (hf : Integrable f (μ.prod ν)) (hm : StronglyMeasurable f) :
    (μ.prod ν)[f | fstSigma P T] =ᵐ[μ.prod ν] fun p => ∫ t, f (p.1,t) ∂ν := by
  symm
  let g (p : P) := ∫ t, f (p,t) ∂ν
  have hg : Integrable g μ := hf.integral_prod_left
  have hgi : Integrable (fun p : P × T => g p.1) (μ.prod ν) :=
    (measurePreserving_fst (μ := μ) (ν := ν)).integrable_comp_of_integrable hg
  apply ae_eq_condExp_of_forall_setIntegral_eq (fstSigma_le P T) hf
    (fun s _ _ => hgi.integrableOn)
  · intro s hs _
    obtain ⟨U,hU,rfl⟩ := hs
    have heq : Prod.fst ⁻¹' U = U ×ˢ (univ : Set T) := by
      ext p
      simp
    rw [heq,setIntegral_prod _ hgi.integrableOn,setIntegral_prod _ hf.integrableOn]
    simp [g]
  · exact (hm.integral_prod_right'.comp_measurable (show
      @Measurable (P × T) P (fstSigma P T) _ Prod.fst from Measurable.of_comap_le le_rfl)).aestronglyMeasurable

/-- Exact transfer of the conditional role failure law across two
independent factors, when the role prefix and tail have the right marginals. -/
theorem product_condExp_pullback {P T A B : Type*}
    [MeasurableSpace P] [MeasurableSpace T] [MeasurableSpace A] [MeasurableSpace B]
    (νp : Measure P) [IsProbabilityMeasure νp] (νt : Measure T) [IsProbabilityMeasure νt]
    (μp : Measure A) [IsProbabilityMeasure μp] (μt : Measure B) [IsProbabilityMeasure μt]
    (p : P → A) (t : T → B)
    (hp : MeasurePreserving p νp μp) (ht : MeasurePreserving t νt μt)
    (f : A × B → ℝ) (hf : Integrable f (μp.prod μt)) (hm : StronglyMeasurable f) :
    (νp.prod νt)[(fun x : P × T => f (p x.1,t x.2)) | fstSigma P T] =ᵐ[νp.prod νt]
      fun x => (μp.prod μt)[f | fstSigma A B] (p x.1,t x.2) := by
  have hφ : MeasurePreserving (fun x : P × T => (p x.1,t x.2)) (νp.prod νt) (μp.prod μt) := by
    refine ⟨hp.measurable.prodMap ht.measurable,?_⟩
    change Measure.map (Prod.map p t) (νp.prod νt) = _
    rw [← Measure.map_prod_map νp νt hp.measurable ht.measurable,hp.map_eq,ht.map_eq]
  have h1 := condExp_prod_fst νp νt (fun x => f (p x.1,t x.2))
    (hφ.integrable_comp_of_integrable hf) (hm.comp_measurable hφ.measurable)
  have h2 := condExp_prod_fst μp μt f hf hm
  refine h1.trans ?_
  have H := hφ.quasiMeasurePreserving.ae_eq_comp h2
  filter_upwards [H] with x hx
  change (μp.prod μt)[f | fstSigma A B] (p x.1,t x.2) = _ at hx
  rw [hx]
  have he := Measurable.stronglyMeasurable
    (hm.measurable.comp (Measurable.prodMk measurable_const measurable_id) : Measurable (fun y => f (p x.1,y)))
  symm
  rw [← ht.map_eq]
  exact integral_map_of_stronglyMeasurable ht.measurable he

#print axioms condExp_prod_fst
#print axioms product_condExp_pullback
end PrefixHitting
end Green17
