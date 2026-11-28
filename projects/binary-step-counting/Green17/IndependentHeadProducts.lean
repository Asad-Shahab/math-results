module
public import Green17.InterleaveProductMeasure
public import Mathlib.Probability.Independence.Basic

public section
open MeasureTheory ProbabilityTheory
namespace Green17.PrefixHitting

/-- Split two independent product factors into heads and tails without
discarding the internal dependence between roles in either factor. -/
theorem indepFun_product_heads_tails
    {Ω Ξ H T I J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace H]
    [MeasurableSpace T] [MeasurableSpace I] [MeasurableSpace J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (p : Ω → H) (t : Ω → T) (q : Ξ → I) (s : Ξ → J)
    (hp : Measurable p) (ht : Measurable t) (hq : Measurable q) (hs : Measurable s)
    (h0 : IndepFun p t μ) (h1 : IndepFun q s ν) :
    IndepFun (fun x : Ω × Ξ => (p x.1,q x.2)) (fun x => (t x.1,s x.2)) (μ.prod ν) := by
  let A := μ.map p
  let B := μ.map t
  let C := ν.map q
  let D := ν.map s
  have : IsProbabilityMeasure A := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure B := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure C := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure D := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  have hA : μ.map (fun x => (p x,t x)) = A.prod B := h0.map_prod_eq_prod_map_map hp.aemeasurable ht.aemeasurable
  have hC : ν.map (fun x => (q x,s x)) = C.prod D := h1.map_prod_eq_prod_map_map hq.aemeasurable hs.aemeasurable
  let f : Ω → H × T := fun x => (p x,t x)
  let g : Ξ → I × J := fun x => (q x,s x)
  let e : (H × T) × (I × J) → (H × I) × (T × J) :=
    fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2))
  have he : MeasurePreserving e ((A.prod B).prod (C.prod D)) ((A.prod C).prod (B.prod D)) :=
    Green17.measurePreserving_interleave A B C D
  apply (indepFun_iff_map_prod_eq_prod_map_map
    ((hp.comp measurable_fst).prodMk (hq.comp measurable_snd)).aemeasurable
    ((ht.comp measurable_fst).prodMk (hs.comp measurable_snd)).aemeasurable).2
  change (μ.prod ν).map (e ∘ Prod.map f g) =
    ((μ.prod ν).map (Prod.map p q)).prod ((μ.prod ν).map (Prod.map t s))
  rw [← Measure.map_map he.measurable ((hp.prodMk ht).prodMap (hq.prodMk hs)),
    ← Measure.map_prod_map μ ν (hp.prodMk ht) (hq.prodMk hs), hA,hC,
    ← Measure.map_prod_map μ ν hp hq, ← Measure.map_prod_map μ ν ht hs]
  exact he.map_eq

#print axioms indepFun_product_heads_tails
end Green17.PrefixHitting
