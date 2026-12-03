module
public import Green17.CountableSliceWeak
public import Mathlib.MeasureTheory.Integral.Bochner.Set

public section
open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction BigOperators
namespace Green17.SymmetricChaos

/-- Exact algebraic relations in the physical finite vector survive weak
limits, without uniform moment assumptions on the tested relation itself. -/
theorem weakLimit_continuous_zero_ae {I E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (U : Filter I) [U.NeBot] (ν : I → ProbabilityMeasure E) (ν₀ : ProbabilityMeasure E)
    (hv : Tendsto ν U (𝓝 ν₀)) (f : E → ℝ) (hf : Continuous f)
    (h₀ : ∀ᶠ i in U, f =ᵐ[(ν i : Measure E)] 0) : f =ᵐ[(ν₀ : Measure E)] 0 := by
  let F (x : E) := min |f x| 1
  have hF : Continuous F := hf.abs.min continuous_const
  have hpos (x : E) : 0 ≤ F x := le_min (abs_nonneg _) zero_le_one
  have hle (x : E) : F x ≤ 1 := min_le_right _ _
  let g : E →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨F,hF⟩ 2 (fun a b => by
    rw [Real.dist_eq]
    change |F a - F b| ≤ 2
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hpos a),abs_of_nonneg (hpos b)]; linarith [hle a,hle b]))
  have hG := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp hv g
  have hZ : (fun i => ∫ x, g x ∂(ν i : Measure E)) =ᶠ[U] fun _ => 0 := by
    filter_upwards [h₀] with i hi
    rw [← integral_zero]
    apply integral_congr_ae
    filter_upwards [hi] with x hx
    change min |f x| 1 = 0
    rw [show f x = 0 from hx, abs_zero, min_eq_left zero_le_one]
  have hI : (∫ x, F x ∂(ν₀ : Measure E)) = 0 :=
    tendsto_nhds_unique (hG.congr' hZ) tendsto_const_nhds
  have hFi : Integrable F (ν₀ : Measure E) :=
    (integrable_const (1:ℝ)).mono' hF.measurable.aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hpos x)]; exact hle x)
  have H := (integral_eq_zero_iff_of_nonneg_ae (.of_forall hpos) hFi).1 hI
  filter_upwards [H] with x hx
  change min |f x| 1 = 0 at hx
  by_contra h
  exact (ne_of_gt (lt_min (abs_pos.mpr h) zero_lt_one)) hx

#print axioms weakLimit_continuous_zero_ae
end Green17.SymmetricChaos
