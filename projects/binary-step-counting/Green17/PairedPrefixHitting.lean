module
public import Green17.InterleaveProductMeasure
public import Green17.ProductShiftHitting

/-! Two explicitly split independent prefix laws combine to give
same-set hitting on their product, even for nonrectangular sets. -/
public section
open MeasureTheory Set
open scoped ENNReal
namespace Green17.PrefixHitting

theorem sameSetHit_product_of_common_splits
    {G E : Type*}
    [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableAdd₂ G]
    [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (μG γG : Measure G) (μE γE : Measure E)
    [IsProbabilityMeasure γG] [IsProbabilityMeasure γE] [SigmaFinite μG] [SigmaFinite μE]
    [(μG.prod μE).IsAddLeftInvariant] [(μG.prod μE).InnerRegular]
    [IsLocallyFiniteMeasure (μG.prod μE)]
    (ξG : Measure (G × G × G)) (ξE : Measure (E × E × E))
    [IsProbabilityMeasure ξG] [IsProbabilityMeasure ξE]
    (hG : μG ≪ γG) (hG' : γG ≪ μG) (hE : μE ≪ γE) (hE' : γE ≪ μE)
    (hsG : chargesNeighborhoods ξG (0,0,0)) (hsE : chargesNeighborhoods ξE (0,0,0))
    (B : Set (G × E)) (hm : MeasurableSet B) (hp : 0 < (γG.prod γE) B) :
    0 < (((γG.prod ξG).map (fun q => (q.2.1+q.1,q.2.2.1+q.1,q.2.2.2+q.1))).prod
      ((γE.prod ξE).map (fun q => (q.2.1+q.1,q.2.2.1+q.1,q.2.2.2+q.1))))
      {q | (q.1.1,q.2.1) ∈ B ∧ (q.1.2.1,q.2.2.1) ∈ B ∧ (q.1.2.2,q.2.2.2) ∈ B} := by
  let FG : G × (G × G × G) → G × G × G := fun q => (q.2.1+q.1,q.2.2.1+q.1,q.2.2.2+q.1)
  let FE : E × (E × E × E) → E × E × E := fun q => (q.2.1+q.1,q.2.2.1+q.1,q.2.2.2+q.1)
  have hg : Measurable FG := by dsimp [FG]; fun_prop
  have he : Measurable FE := by dsimp [FE]; fun_prop
  let T : Set ((G × G × G) × (E × E × E)) :=
    {q | (q.1.1,q.2.1) ∈ B ∧ (q.1.2.1,q.2.2.1) ∈ B ∧ (q.1.2.2,q.2.2.2) ∈ B}
  have hT : MeasurableSet T := (hm.preimage (by fun_prop)).inter
    ((hm.preimage (by fun_prop)).inter (hm.preimage (by fun_prop)))
  change 0 < (((γG.prod ξG).map FG).prod ((γE.prod ξE).map FE)) T
  rw [Measure.map_prod_map _ _ hg he]
  let f : ((G×E) × ((G×G×G)×(E×E×E))) → _ :=
    fun q => ((q.1.1,q.2.1),(q.1.2,q.2.2))
  have hf : MeasurePreserving f ((γG.prod γE).prod (ξG.prod ξE)) ((γG.prod ξG).prod (γE.prod ξE)) :=
    measurePreserving_interleave γG γE ξG ξE
  rw [← hf.map_eq,Measure.map_map (hg.prodMap he) hf.measurable,
    Measure.map_apply ((hg.prodMap he).comp hf.measurable) hT]
  exact sameSetHit_prod_common_add μG γG μE γE ξG ξE hG hG' hE hE' hsG hsE B hm hp

#print axioms sameSetHit_product_of_common_splits
end Green17.PrefixHitting
