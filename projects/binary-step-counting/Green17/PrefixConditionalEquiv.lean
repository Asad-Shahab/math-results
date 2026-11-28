module
public import Green17.ProductPrefixConditional

/-! Transport the independent prefix/tail conditional law back to the
original model by measure-preserving coordinate identifications. -/
public section
open MeasureTheory Set
namespace Green17
namespace PrefixHitting

theorem condExp_measurableEquiv_comap
    {A B : Type*} [mA : MeasurableSpace A] [mB : MeasurableSpace B]
    (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure B) [IsProbabilityMeasure ν]
    (e : A ≃ᵐ B) (he : MeasurePreserving e μ ν) (J : MeasurableSpace B) (hJ : J ≤ mB)
    (f : B → ℝ) (hf : Integrable f ν) :
    letI : MeasurableSpace B := mB
    μ[f ∘ e.toEquiv | J.comap e.toEquiv] =ᵐ[μ] (ν[f | J]) ∘ e.toEquiv := by
  let : MeasurableSpace B := mB
  have heM : @Measurable A B mA mB e.toEquiv := e.measurable
  have hJe : J.comap e.toEquiv ≤ mA :=
    (MeasurableSpace.comap_mono hJ).trans heM.comap_le
  have hg : Integrable ((ν[f | J]) ∘ e.toEquiv) μ := he.integrable_comp_of_integrable integrable_condExp
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hJe (he.integrable_comp_of_integrable hf)
    (fun s _ _ => hg.integrableOn)
  · intro s hs _
    obtain ⟨U,hU,rfl⟩ := hs
    calc
      _ = ∫ y in U, (ν[f | J]) y ∂ν :=
        he.setIntegral_preimage_emb e.measurableEmbedding _ _
      _ = ∫ y in U, f y ∂ν := setIntegral_condExp hJ hf hU
      _ = _ := (he.setIntegral_preimage_emb e.measurableEmbedding f U).symm
  · exact (stronglyMeasurable_condExp.comp_measurable
      (show @Measurable A B (J.comap e.toEquiv) J e.toEquiv from Measurable.of_comap_le le_rfl)).aestronglyMeasurable

/-- The joint conditional law is the marginal one after independent
orthogonal-prefix coordinates are identified by measure-preserving equivalences. -/
theorem condExp_independent_prefix_under_equiv
    {Ω X P T A B : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace P] [MeasurableSpace T] [MeasurableSpace A] [MeasurableSpace B]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (μ : Measure X) [IsProbabilityMeasure μ]
    (νp : Measure P) [IsProbabilityMeasure νp] (νt : Measure T) [IsProbabilityMeasure νt]
    (μp : Measure A) [IsProbabilityMeasure μp] (μt : Measure B) [IsProbabilityMeasure μt]
    (eΩ : Ω ≃ᵐ P × T) (eX : X ≃ᵐ A × B)
    (heΩ : MeasurePreserving eΩ ν (νp.prod νt)) (heX : MeasurePreserving eX μ (μp.prod μt))
    (p : P → A) (t : T → B)
    (hp : MeasurePreserving p νp μp) (ht : MeasurePreserving t νt μt)
    (Y : Ω → X) (hY : MeasurePreserving Y ν μ)
    (hcompat : ∀ x, eX (Y x) = (p (eΩ x).1,t (eΩ x).2))
    (f : X → ℝ) (hf : Integrable f μ) (hm : StronglyMeasurable f) :
    ν[f ∘ Y | (fstSigma P T).comap eΩ] =ᵐ[ν]
      (μ[f | (fstSigma A B).comap eX]) ∘ Y := by
  let g := f ∘ eX.symm
  have hg : Integrable g (μp.prod μt) := heX.symm eX |>.integrable_comp_of_integrable hf
  have hm' : StronglyMeasurable g := hm.comp_measurable eX.symm.measurable
  have h0 := condExp_measurableEquiv_comap ν (νp.prod νt) eΩ heΩ (fstSigma P T)
    (fstSigma_le P T) (fun x => g (p x.1,t x.2))
    (by
      have hP : MeasurePreserving (fun z : P × T => (p z.1,t z.2)) (νp.prod νt) (μp.prod μt) := by
        refine ⟨hp.measurable.prodMap ht.measurable,?_⟩
        change Measure.map (Prod.map p t) (νp.prod νt) = _
        rw [← Measure.map_prod_map νp νt hp.measurable ht.measurable,hp.map_eq,ht.map_eq]
      exact hP.integrable_comp_of_integrable hg)
  have hleft : ((fun x : P × T => g (p x.1,t x.2)) ∘ eΩ.toEquiv) = f ∘ Y := by
    funext x
    change f (eX.symm (p (eΩ x).1,t (eΩ x).2)) = f (Y x)
    rw [← hcompat x,eX.symm_apply_apply]
  rw [hleft] at h0
  refine h0.trans ?_
  have h1 := product_condExp_pullback νp νt μp μt p t hp ht g hg hm'
  have HH := heΩ.quasiMeasurePreserving.ae_eq_comp h1
  refine HH.trans ?_
  have h2 := condExp_measurableEquiv_comap μ (μp.prod μt) eX heX (fstSigma A B)
    (fstSigma_le A B) g hg
  have hr : g ∘ eX.toEquiv = f := by
    funext x
    exact congrArg f (eX.symm_apply_apply x)
  rw [hr] at h2
  have HH' := hY.quasiMeasurePreserving.ae_eq_comp h2.symm
  filter_upwards [HH'] with x hx
  change ((μp.prod μt)[g | fstSigma A B]) (p (eΩ x).1,t (eΩ x).2) = _
  rw [← hcompat x]
  exact hx

#print axioms condExp_independent_prefix_under_equiv
end PrefixHitting
end Green17
