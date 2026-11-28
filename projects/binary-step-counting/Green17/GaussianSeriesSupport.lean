module
public import Green17.GaussianCoordinateSupport
public import Green17.GaussianGramSeries

public section
open MeasureTheory Filter
open scoped Topology BigOperators InnerProductSpace
namespace Green17.SymmetricChaos

variable (ν : ProbabilityMeasure (ℕ → ℝ)) (K : ℕ → ℕ → ℝ) (hν : HasGaussianCoordinateLaws ν K)
variable (Q : Set ℕ)
local notation "V" => ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)
local notation "R" => (LinearMap.range (LinearIsometry.toLinearMap (wickRestrictLp Q (ν : Measure (ℕ → ℝ)))))

theorem gaussianCoordinateSeries_mem_range {I : Type*}
    (k : I → ℕ) (a : I → ℝ) (z : V)
    (hQ : ∀ j, a j ≠ 0 → k j ∈ Q)
    (hs : HasSum (fun j => a j • gaussianCoordinateL2 ν K hν (k j)) z) :
    z ∈ Set.range (wickRestrictLp Q (ν : Measure (ℕ → ℝ))) := by
  apply (wickRestrictLp_range_closed Q (ν : Measure (ℕ → ℝ))).mem_of_tendsto hs
  apply Eventually.of_forall
  intro s
  change (∑ j ∈ s, a j • gaussianCoordinateL2 ν K hν (k j)) ∈ R
  apply Submodule.sum_mem
  intro j hj
  by_cases h : a j = 0
  · rw [h,zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (gaussianCoordinateL2_mem_range ν K hν Q (k j) (hQ j h))

/-- A residual coordinate plus a raw series is a function of the residual
and only the raw coordinates that actually occur in the series. -/
theorem gaussianCoordinate_residual_series_support {I : Type*} (r n : ℕ)
    (k : I → ℕ) (a : I → ℝ) (hr : r ∈ Q)
    (hQ : ∀ j, a j ≠ 0 → k j ∈ Q)
    (hs : HasSum (fun j => a j • gaussianCoordinateL2 ν K hν (k j))
      (gaussianCoordinateL2 ν K hν n - gaussianCoordinateL2 ν K hν r)) :
    gaussianCoordinateL2 ν K hν n ∈ Set.range (wickRestrictLp Q (ν : Measure (ℕ → ℝ))) := by
  have hA := gaussianCoordinateSeries_mem_range ν K hν Q k a _ hQ hs
  have hB := gaussianCoordinateL2_mem_range ν K hν Q r hr
  change _ ∈ R at hA hB ⊢
  simpa only [sub_add_cancel] using Submodule.add_mem _ hA hB

#print axioms gaussianCoordinate_residual_series_support
end Green17.SymmetricChaos
