module
public import Green17.JointSiteReplacement
public import Mathlib.MeasureTheory.Integral.Prod

public section
open MeasureTheory
namespace Green17.PhaseHaar
open Green17

/-- Averaging the exact six-score block replacement over any unchanged
input law gives the same bound on the two product measures. -/
theorem jointSite_phase_replace_product {Z : Type*} [MeasurableSpace Z]
    (ρ : Measure Z) [SFinite ρ] (A : Z → ℝ) (a : Z → PhaseScoreIndex → ℝ)
    (hl : Integrable (fun zx : Z × JointHybridBlock false =>
      smoothPhase 1 (A zx.1 + jointSiteLinear false (a zx.1) zx.2))
      (ρ.prod (jointHybridBlockMeasure false)))
    (hr : Integrable (fun zx : Z × JointHybridBlock true =>
      smoothPhase 1 (A zx.1 + jointSiteLinear true (a zx.1) zx.2))
      (ρ.prod (jointHybridBlockMeasure true)))
    (htl : Integrable (fun zx : Z × JointHybridBlock false =>
      |jointSiteLinear false (a zx.1) zx.2|^3) (ρ.prod (jointHybridBlockMeasure false)))
    (htr : Integrable (fun zx : Z × JointHybridBlock true =>
      |jointSiteLinear true (a zx.1) zx.2|^3) (ρ.prod (jointHybridBlockMeasure true))) :
    ‖(∫ zx : Z × JointHybridBlock false,
        smoothPhase 1 (A zx.1 + jointSiteLinear false (a zx.1) zx.2)
        ∂ρ.prod (jointHybridBlockMeasure false)) -
      ∫ zx : Z × JointHybridBlock true,
        smoothPhase 1 (A zx.1 + jointSiteLinear true (a zx.1) zx.2)
        ∂ρ.prod (jointHybridBlockMeasure true)‖ ≤
      4 * ((∫ zx : Z × JointHybridBlock false, |jointSiteLinear false (a zx.1) zx.2|^3
        ∂ρ.prod (jointHybridBlockMeasure false)) +
        ∫ zx : Z × JointHybridBlock true, |jointSiteLinear true (a zx.1) zx.2|^3
        ∂ρ.prod (jointHybridBlockMeasure true)) := by
  letI := jointHybridBlockProbability false
  letI := jointHybridBlockProbability true
  rw [integral_prod _ hl, integral_prod _ hr, integral_prod _ htl, integral_prod _ htr]
  let L := fun z => ∫ x, smoothPhase 1 (A z + jointSiteLinear false (a z) x)
    ∂jointHybridBlockMeasure false
  let R := fun z => ∫ x, smoothPhase 1 (A z + jointSiteLinear true (a z) x)
    ∂jointHybridBlockMeasure true
  let UL := fun z => ∫ x, |jointSiteLinear false (a z) x|^3 ∂jointHybridBlockMeasure false
  let UR := fun z => ∫ x, |jointSiteLinear true (a z) x|^3 ∂jointHybridBlockMeasure true
  have hL : Integrable L ρ := hl.integral_prod_left
  have hR : Integrable R ρ := hr.integral_prod_left
  have hUL : Integrable UL ρ := htl.integral_prod_left
  have hUR : Integrable UR ρ := htr.integral_prod_left
  change ‖(∫ z, L z ∂ρ) - ∫ z, R z ∂ρ‖ ≤ 4 * ((∫ z, UL z ∂ρ) + ∫ z, UR z ∂ρ)
  rw [← integral_sub hL hR, ← integral_add hUL hUR, ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (hL.sub hR).norm ((hUL.add hUR).const_mul 4)
      (Filter.Eventually.of_forall fun z => jointSite_phase_replace (A z) (a z)))

#print axioms jointSite_phase_replace_product
end Green17.PhaseHaar
