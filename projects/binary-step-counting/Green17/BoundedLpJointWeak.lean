module
public import Green17.LpFiniteVectorLaw

public section
open MeasureTheory ProbabilityTheory WithLp Filter
open scoped BigOperators Topology
namespace Green17.SymmetricChaos

variable {I J Ω : Type*} [Fintype J] [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
variable (Ωs : I → Type*) [∀ i, MeasurableSpace (Ωs i)]
variable (μ : ∀ i, Measure (Ωs i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- For a uniformly L²-bounded finite vector, convergence of all its phase
tests identifies its weak limit along any filter. -/
theorem lpVectorProbability_tendsto_of_joint_phase
    (L : Filter I) (F : ∀ i, J → Ωs i →₂[μ i] ℝ) (G : J → Ω →₂[ν] ℝ)
    (R : J → ℝ) (hR : ∀ i j, ‖F i j‖ ≤ R j)
    (hc : ∀ t : EuclideanSpace ℝ J, Tendsto
      (fun i => ∫ x, smoothPhase 1 ((∑ j, t.ofLp j • F i j) x) ∂μ i)
      L (𝓝 (∫ x, smoothPhase 1 ((∑ j, t.ofLp j • G j) x) ∂ν))) :
    Tendsto (fun i => lpVectorProbability (F i)) L (𝓝 (lpVectorProbability G)) := by
  classical
  let P (i : I) := lpVectorProbability (F i)
  let B := ∑ j, R j ^ 2
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hb (i : I) : Integrable (fun z : EuclideanSpace ℝ J => ‖z‖^2) (P i : Measure _) ∧
      (∫ z, ‖z‖^2 ∂(P i : Measure (EuclideanSpace ℝ J))) ≤ B := by
    obtain ⟨hint,hM⟩ := lpVectorProbability_secondMoment (F i)
    refine ⟨hint, ?_⟩
    rw [show (P i : Measure (EuclideanSpace ℝ J)) = lpVectorProbability (F i) from rfl, hM]
    exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hR i j) 2
  refine euclideanWeak_of_tight_of_charFun
    (isTightMeasureSet_of_uniformSecondMoment (fun i => (P i : Measure (EuclideanSpace ℝ J))) B hB hb) ?_
  intro t
  simp_rw [lpVectorProbability_charFun]
  exact hc t

#print axioms lpVectorProbability_tendsto_of_joint_phase
end Green17.SymmetricChaos
