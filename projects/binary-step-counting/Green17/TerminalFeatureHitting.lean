module
public import Green17.TerminalCompleteHitting

public section
open MeasureTheory
namespace Green17.PhaseHaar

/-- Same-set hitting passes to any common measurable observation, including a
residual recovered by subtracting Gaussian raw scores before replacing them. -/
theorem sameSetHitting_comp
    {T X Ω K : Type*} [MeasurableSpace T] [MeasurableSpace X]
    [MeasurableSpace Ω] [MeasurableSpace K] (μ : Measure T) (η : Measure Ω)
    (O : T → X) (Y : Fin 3 → Ω → X)
    (h : ∀ Q : Set X, MeasurableSet Q → 0 < μ (O ⁻¹' Q) →
      0 < η {x | ∀ j, Y j x ∈ Q})
    (f : X → K) (hf : Measurable f) (Q : Set K) (hQ : MeasurableSet Q)
    (hpos : 0 < μ ((f ∘ O) ⁻¹' Q)) :
    0 < η {x | ∀ j, f (Y j x) ∈ Q} :=
  h (f ⁻¹' Q) (hf hQ) hpos

#print axioms sameSetHitting_comp
end Green17.PhaseHaar
