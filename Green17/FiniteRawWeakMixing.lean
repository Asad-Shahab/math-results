module
public import Green17.LpVectorWeakLaw
public import Mathlib.MeasureTheory.Integral.Prod

public section
open MeasureTheory Filter
open scoped Topology BigOperators BoundedContinuousFunction
namespace Green17.PhaseHaar

/-- Replacing the Gaussian head by a genuine finite ternary head preserves
each fixed-window weak limit, by conditioning on the finitely many fillings. -/
theorem finiteRaw_product_test_tendsto
    {I A E : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (U : Filter I) (μ : Measure A) [IsProbabilityMeasure μ]
    (ν : I → ProbabilityMeasure E) (ξ₀ : ProbabilityMeasure E)
    (hν : Tendsto ν U (𝓝 ξ₀)) (f : A → E →ᵇ ℂ) :
    Tendsto (fun i => ∫ z : A × E, f z.1 z.2 ∂μ.prod (ν i : Measure E))
      U (𝓝 (∫ z : A × E, f z.1 z.2 ∂μ.prod (ξ₀ : Measure E))) := by
  let e (z : A × E) := f z.1 z.2
  have he : Measurable e := measurable_from_prod_countable_right fun a => (f a).continuous.measurable
  have hB (z : A × E) : ‖e z‖ ≤ ∑ a, ‖f a‖ :=
    ((f z.1).norm_coe_le_norm z.2).trans
      (Finset.single_le_sum (f := fun a => ‖f a‖) (fun a _ => norm_nonneg _) (Finset.mem_univ z.1))
  have heval (ξ : ProbabilityMeasure E) :
      (∫ z : A × E, f z.1 z.2 ∂μ.prod (ξ : Measure E)) =
        ∑ a, μ.real {a} • (∫ x, f a x ∂(ξ : Measure E)) := by
    have hi : Integrable e (μ.prod (ξ : Measure E)) :=
      (integrable_const (∑ a, ‖f a‖)).mono' he.aestronglyMeasurable (.of_forall hB)
    rw [integral_prod e hi]
    exact integral_fintype (Integrable.of_finite)
  simp_rw [heval]
  apply tendsto_finsetSum
  intro a _
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hν (f a)
  exact h.const_smul (μ.real {a})

#print axioms finiteRaw_product_test_tendsto
end Green17.PhaseHaar
