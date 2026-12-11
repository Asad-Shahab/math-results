module
public import Green17.HybridUltralimitDiagonal

public section
open Filter
open scoped Topology
namespace Green17.PhaseHaar

/-- A uniform vanishing cutoff error gives existence of the original
characteristic limit before the terminal law has been identified. -/
theorem exists_tendsto_of_approx_cutoffs {I X : Type*}
    [PseudoMetricSpace X] [CompleteSpace X] (U : Filter I) [U.NeBot]
    (orig : I → X) (hybr : ℕ → I → X) (lim : ℕ → X)
    (ε : ℕ → ℝ) (hzero : Tendsto ε atTop (𝓝 0))
    (hhybr : ∀ n, Tendsto (hybr n) U (𝓝 (lim n)))
    (herr : ∀ n, ∀ᶠ i in U, dist (orig i) (hybr n i) ≤ ε n) :
    ∃ L, Tendsto lim atTop (𝓝 L) ∧ Tendsto orig U (𝓝 L) := by
  have hdist (n m : ℕ) : dist (lim n) (lim m) ≤ ε n + ε m := by
    apply le_of_tendsto ((hhybr n).dist (hhybr m))
    filter_upwards [herr n,herr m] with i hn hm
    rw [dist_comm] at hn
    exact (dist_triangle (hybr n i) (orig i) (hybr m i)).trans (add_le_add hn hm)
  have hc : CauchySeq lim := by
    apply Metric.cauchySeq_iff.2
    intro δ hδ
    obtain ⟨N,hN⟩ := (eventually_atTop.1
      (hzero.eventually (gt_mem_nhds (show 0 < δ/2 by positivity))))
    exact ⟨N,fun n hn m hm => (hdist n m).trans_lt (by linarith [hN n hn,hN m hm])⟩
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨L,hL,tendsto_of_eventually_approx_cutoffs U orig hybr lim L ε hzero hL hhybr herr⟩

#print axioms exists_tendsto_of_approx_cutoffs
end Green17.PhaseHaar
