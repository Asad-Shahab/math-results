module
public import Green17.CompactShiftHitting
public import Green17.NeighborhoodSupport

/-! Assemble compact-phase and finite Gaussian common/residual factors, using
their product Haar class and the support at zero of both residuals. -/
public section
open MeasureTheory Set
open scoped ENNReal Topology
namespace Green17.PrefixHitting

theorem sameSetHit_prod_common_add
    {G E : Type*}
    [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableAdd₂ G]
    [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [T2Space E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (μG γG : Measure G) (μE γE : Measure E)
    [IsProbabilityMeasure γG] [IsProbabilityMeasure γE]
    [SigmaFinite μG] [SigmaFinite μE]
    [(μG.prod μE).IsAddLeftInvariant] [(μG.prod μE).InnerRegular]
    [IsLocallyFiniteMeasure (μG.prod μE)]
    (ξG : Measure (G × G × G)) (ξE : Measure (E × E × E))
    [IsProbabilityMeasure ξG] [IsProbabilityMeasure ξE]
    (hG : μG ≪ γG) (hG' : γG ≪ μG)
    (hE : μE ≪ γE) (hE' : γE ≪ μE)
    (hsG : chargesNeighborhoods ξG (0,0,0))
    (hsE : chargesNeighborhoods ξE (0,0,0))
    (B : Set (G × E)) (hm : MeasurableSet B) (hp : 0 < (γG.prod γE) B) :
    0 < ((γG.prod γE).prod (ξG.prod ξE))
      {q | (q.2.1.1 + q.1.1, q.2.2.1 + q.1.2) ∈ B ∧
        (q.2.1.2.1 + q.1.1, q.2.2.2.1 + q.1.2) ∈ B ∧
        (q.2.1.2.2 + q.1.1, q.2.2.2.2 + q.1.2) ∈ B} := by
  let T := (G × G × G) × (E × E × E)
  let W := G × E
  let f : T → W × W × W := fun z =>
    ((z.1.1,z.2.1),(z.1.2.1,z.2.2.1),(z.1.2.2,z.2.2.2))
  have hf : Continuous f := by dsimp [f]; fun_prop
  let ξ := (ξG.prod ξE).map f
  have : IsProbabilityMeasure ξ :=
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mpr inferInstance
  have hs : chargesNeighborhoods ξ (0,0,0) := by
    have h := chargesNeighborhoods_prod ξG ξE (0,0,0) (0,0,0) hsG hsE
    exact chargesNeighborhoods_map _ f hf.measurable hf _ h
  have HH := sameSetHit_common_add (μG.prod μE) (γG.prod γE) ξ (hG.prod hE)
    (triple_zero_neighborhood ξ hs) B hm hp (hG'.prod hE')
  let D : Set (W × (W × W × W)) := {q |
    q.2.1 + q.1 ∈ B ∧ q.2.2.1 + q.1 ∈ B ∧ q.2.2.2 + q.1 ∈ B}
  have hD : MeasurableSet D := (hm.preimage (by fun_prop)).inter
    ((hm.preimage (by fun_prop)).inter (hm.preimage (by fun_prop)))
  change 0 < ((γG.prod γE).prod ξ) D at HH
  rw [show (γG.prod γE).prod ξ = ((γG.prod γE).prod (ξG.prod ξE)).map (Prod.map id f) by
    simpa [ξ] using (Measure.map_prod_map (γG.prod γE) (ξG.prod ξE) measurable_id hf.measurable),
    Measure.map_apply (measurable_id.prodMap hf.measurable) hD] at HH
  exact HH

#print axioms sameSetHit_prod_common_add
end Green17.PrefixHitting
