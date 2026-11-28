module
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Basic

public section
open MeasureTheory ProbabilityTheory Set
namespace Green17.PrefixHitting

/-- On an independent head/tail split, conditioning an arbitrary integrable
function of the two variables on the head is integration in the tail law. -/
theorem condExp_jointHead_eq_integral_tail {Ω H T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → H) (Y : Ω → T) (hx : Measurable X) (hy : Measurable Y)
    (hind : IndepFun X Y μ)
    (g : H × T → ℝ) (hg : StronglyMeasurable g)
    (hgi : Integrable (fun ω => g (X ω,Y ω)) μ) :
    μ[(fun ω => g (X ω,Y ω)) | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω => ∫ y, g (X ω,y) ∂μ.map Y := by
  let A := μ.map X
  let B := μ.map Y
  let Z : Ω → H × T := fun ω => (X ω,Y ω)
  have : IsProbabilityMeasure A := (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure B := (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).mpr inferInstance
  have hz : Measurable Z := hx.prodMk hy
  have he : μ.map Z = A.prod B := hind.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable
  have hi : Integrable g (A.prod B) := by
    rw [← he]
    exact (integrable_map_measure hg.aestronglyMeasurable hz.aemeasurable).2 hgi
  let q (x : H) := ∫ y, g (x,y) ∂B
  have hq : StronglyMeasurable q := hg.integral_prod_right'
  have hqi : Integrable (q ∘ X) μ := hi.integral_prod_left.comp_measurable hx
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hx.comap_le hgi
     (fun _ _ _ => hqi.integrableOn) ?_ ?_
  · intro s hs _
    obtain ⟨t,ht,rfl⟩ := hs
    have htZ : Z ⁻¹' (t ×ˢ univ) = X ⁻¹' t := by ext ω; simp [Z]
    change (∫ ω in X ⁻¹' t, q (X ω) ∂μ) = ∫ ω in X ⁻¹' t, g (Z ω) ∂μ
    rw [← setIntegral_map ht hq.aestronglyMeasurable hx.aemeasurable]
    rw [← htZ, ← setIntegral_map (ht.prod MeasurableSet.univ) hg.aestronglyMeasurable hz.aemeasurable,
      he]
    simpa only [setIntegral_univ,q,A] using (setIntegral_prod (s := t) (t := univ) g hi.integrableOn).symm
  · change AEStronglyMeasurable[MeasurableSpace.comap X inferInstance] (q ∘ X) μ
    have hXm : @Measurable Ω H (MeasurableSpace.comap X inferInstance) _ X := fun s hs => ⟨s,hs,rfl⟩
    exact (hq.measurable.comp hXm).stronglyMeasurable.aestronglyMeasurable

/-- The marginal conditional acceptance is unchanged if one observes all
three heads: independence makes both conditionals integrate the same tail. -/
theorem condExp_jointHead_eq_marginal {Ω M H P T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace M] [MeasurableSpace H] [MeasurableSpace P]
    [MeasurableSpace T] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (μ : Measure M) [IsProbabilityMeasure μ]
    (X : Ω → M) (hm : MeasurePreserving X ν μ)
    (H₀ : Ω → H) (hH₀ : Measurable H₀)
    (p : M → P) (hp : Measurable p) (t : M → T) (ht : Measurable t)
    (s : H → P) (hs : Measurable s) (hsel : p ∘ X = s ∘ H₀)
    (hI : IndepFun p t μ) (hJ : IndepFun H₀ (t ∘ X) ν)
    (g : P × T → ℝ) (hg : StronglyMeasurable g)
    (hi : Integrable (fun x => g (p x,t x)) μ) :
    ν[(fun x => g (p (X x),t (X x))) | MeasurableSpace.comap H₀ inferInstance] =ᵐ[ν]
      (μ[(fun x => g (p x,t x)) | MeasurableSpace.comap p inferInstance]) ∘ X := by
  let u (x : H × T) := g (s x.1,x.2)
  have hu : StronglyMeasurable u := (hg.measurable.comp
    ((hs.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  have hs' (x : Ω) : p (X x) = s (H₀ x) := congrFun hsel x
  have hfun : (fun x => u (H₀ x,(t ∘ X) x)) = (fun x => g (p x,t x)) ∘ X := by
    funext x
    simp only [Function.comp_apply,u,hs']
  have hi' : Integrable (fun x => u (H₀ x,(t ∘ X) x)) ν := by
    have hiMap : Integrable (fun x => g (p x,t x)) (ν.map X) := by rwa [hm.map_eq]
    rw [hfun]
    exact hiMap.comp_measurable hm.measurable
  have hL := condExp_jointHead_eq_integral_tail ν H₀ (t ∘ X) hH₀ (ht.comp hm.measurable)
    hJ u hu hi'
  rw [hfun] at hL
  have hR := condExp_jointHead_eq_integral_tail μ p t hp ht hI g hg hi
  have hR' := ae_of_ae_map hm.measurable.aemeasurable (by rwa [hm.map_eq])
  have hTail : ν.map (t ∘ X) = μ.map t := by
    rw [← Measure.map_map ht hm.measurable,hm.map_eq]
  filter_upwards [hL,hR'] with x hLx hRx
  refine hLx.trans (Eq.trans ?_ hRx.symm)
  simp only [u,← hs',hTail]

#print axioms condExp_jointHead_eq_marginal
#print axioms condExp_jointHead_eq_integral_tail
end Green17.PrefixHitting
