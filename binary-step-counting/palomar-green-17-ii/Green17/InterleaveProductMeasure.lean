module
public import Mathlib.MeasureTheory.Measure.Prod

/-! Reordering independent common and residual samples. -/
public section
open MeasureTheory
namespace Green17

theorem measurePreserving_interleave {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [IsFiniteMeasure a] [IsFiniteMeasure b] [IsFiniteMeasure c] [IsFiniteMeasure d] :
    MeasurePreserving (fun x : (A×B) × (C×D) => ((x.1.1,x.2.1),(x.1.2,x.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have e1 := measurePreserving_prodAssoc a b (c.prod d)
  have e2 := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc b c d).symm
  have e3 := (MeasurePreserving.id a).prod
    ((Measure.measurePreserving_swap (μ := b) (ν := c)).prod (MeasurePreserving.id d))
  have e4 := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc c b d)
  have e5 := (measurePreserving_prodAssoc a c (b.prod d)).symm
  exact e5.comp (e4.comp (e3.comp (e2.comp e1)))

#print axioms measurePreserving_interleave
end Green17
