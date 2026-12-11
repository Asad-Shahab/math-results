module
public import Green17.PhysicalHeadScoreIsometry
public import Green17.PrefixCondExpPolynomial
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

public section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.PhaseHaar

variable {H T I : Type*} [MeasurableSpace H] [MeasurableSpace T] [Fintype I]
variable (μ : Measure H) [SFinite μ] (ν : Measure T) [SFinite ν]

theorem memLp_separated_mul (f : H → ℝ) (g : T → ℝ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun p : H × T => f p.1 * g p.2) 2 (μ.prod ν) := by
  have hms : AEStronglyMeasurable (fun p : H × T => f p.1 * g p.2) (μ.prod ν) := by
    exact (hf.aestronglyMeasurable.comp_fst).mul (hg.aestronglyMeasurable.comp_snd)
  apply (memLp_two_iff_integrable_sq hms).2
  simpa only [mul_pow] using
    ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf).mul_prod
      ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).1 hg)

theorem memLp_separated_sum (f : I → H → ℝ) (g : I → T → ℝ)
    (hf : ∀ i, MemLp (f i) 2 μ) (hg : ∀ i, MemLp (g i) 2 ν) :
    MemLp (fun p : H × T => ∑ i, f i p.1 * g i p.2) 2 (μ.prod ν) := by
  have hh := memLp_finsetSum' (Finset.univ : Finset I) (fun i _ => memLp_separated_mul μ ν _ _ (hf i) (hg i))
  convert hh using 1
  funext p
  rw [Finset.sum_apply]

theorem integrate_tail_memLp [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : H × T → ℝ) (hf : Measurable f) (hF : MemLp f 2 (μ.prod ν)) :
    MemLp (fun x => ∫ y, f (x,y) ∂ν) 2 μ := by
  let avg (x : H) := ∫ y, f (x,y) ∂ν
  have havg : StronglyMeasurable avg := hf.stronglyMeasurable.integral_prod_right'
  let hc := condExp_productRead (μ.prod ν) μ ν id (MeasurePreserving.id _) f
    hf.stronglyMeasurable (hF.integrable one_le_two)
  let hle := headReadSpace_le (μ.prod ν) μ ν id (MeasurePreserving.id _)
  let g : (H × T) →₂[μ.prod ν] ℝ := condExpL2 ℝ ℝ hle (hF.toLp f)
  have he : (g : H × T → ℝ) =ᵐ[μ.prod ν] avg ∘ Prod.fst :=
    (hF.condExpL2_ae_eq_condExp hle).trans hc
  rw [← (measurePreserving_fst (μ := μ) (ν := ν)).map_eq]
  exact (memLp_map_measure_iff havg.aestronglyMeasurable measurable_fst.aemeasurable).2
    ((memLp_congr_ae he).mp (Lp.memLp g))

#print axioms memLp_separated_sum
#print axioms integrate_tail_memLp
end Green17.PhaseHaar
