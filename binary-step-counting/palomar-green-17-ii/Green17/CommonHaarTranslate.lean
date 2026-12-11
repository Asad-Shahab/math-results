module
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Group.Measure

/-! A common diagonal translate leaves the Haar law on the joint
compact subgroup exactly unchanged. -/
public section
open MeasureTheory Set
open scoped ENNReal
namespace Green17
namespace PrefixHitting

/-- Averaging a probability's shifts in a group preserves a left invariant
measure, whether or not the shift law itself is invariant. -/
theorem map_add_prod_leftInvariant {A G : Type*} [MeasurableSpace A]
    [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure G) [SFinite ν] [ν.IsAddLeftInvariant]
    (T : A → G) (hT : Measurable T) :
    (μ.prod ν).map (fun z : A × G => T z.1 + z.2) = ν := by
  ext s hs
  have hmap : Measurable (fun z : A × G => T z.1 + z.2) :=
    (hT.comp measurable_fst).add measurable_snd
  rw [Measure.map_apply hmap hs, Measure.prod_apply (hs.preimage hmap)]
  have h (x : A) : ν ((fun y : G => (x,y)) ⁻¹' ((fun z : A × G => T z.1 + z.2) ⁻¹' s)) = ν s :=
    measure_preimage_add ν (T x) s
  simp [h]

#print axioms map_add_prod_leftInvariant
end PrefixHitting
end Green17
