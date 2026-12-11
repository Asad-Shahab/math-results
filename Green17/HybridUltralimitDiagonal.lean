module
public import Green17.FiniteHybridCompletion

public section
open Filter
open scoped Topology
namespace Green17.PhaseHaar

/-- Apply the selective replacement estimate before the physical limit.
The head cutoff may go to infinity only after taking each fixed-cutoff limit. -/
theorem tendsto_of_eventually_approx_cutoffs {I X : Type*} [PseudoMetricSpace X]
    (U : Filter I) (orig : I → X) (hybr : ℕ → I → X) (lim : ℕ → X) (L : X)
    (ε : ℕ → ℝ) (hzero : Tendsto ε atTop (𝓝 0))
    (hlim : Tendsto lim atTop (𝓝 L))
    (hhybr : ∀ n, Tendsto (hybr n) U (𝓝 (lim n)))
    (herr : ∀ n, ∀ᶠ i in U, dist (orig i) (hybr n i) ≤ ε n) :
    Tendsto orig U (𝓝 L) := by
  apply Metric.tendsto_nhds.2
  intro δ hδ
  have h₁ : ∀ᶠ n in atTop, ε n < δ/3 := hzero.eventually (gt_mem_nhds (by positivity))
  have h₂ := (Metric.tendsto_nhds.1 hlim) (δ/3) (by positivity)
  obtain ⟨n,hε,hL⟩ := (h₁.and h₂).exists
  filter_upwards [herr n,(Metric.tendsto_nhds.1 (hhybr n)) (δ/3) (by positivity)] with i he hh
  have hh' := dist_triangle (orig i) (hybr n i) L
  have hL' := dist_triangle (hybr n i) (lim n) L
  linarith

#print axioms tendsto_of_eventually_approx_cutoffs
end Green17.PhaseHaar
