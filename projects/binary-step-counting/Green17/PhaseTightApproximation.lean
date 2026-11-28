module
public import Green17.PhaseFiniteIndependence

/-! Phase independence survives arbitrarily good mean-distance approximation
by finite low-degree feature families. -/
public section
open MeasureTheory Filter Set BoundedContinuousFunction
open scoped BigOperators Topology NNReal
namespace Green17.PhaseHaar

variable {G S J : Type*} [AddCommGroup G] [Countable G] [Fintype J] {N : ℕ → ℕ}
variable (F : G →+ (S → ScalarPhaseArray N)) (D : Set (Fin 3 → S))
variable [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
variable (μ : Measure D) [IsProbabilityMeasure μ]

variable (g : (J → ℂ) →ᵇ ℝ)

@[expose] noncomputable def empiricalMixedMoment
    (y : (n : ℕ) → (Fin (N n) → D) → (J → ℂ)) (a : Fin 3 → G) (n : ℕ) : ℂ :=
  ∫ z, g z.2 • phaseTest (phaseResonance F D) a z.1 ∂(empiricalPhaseFeatures F D μ y n).val

omit [Countable G] in
private theorem norm_mix_sub_le (L : ℝ≥0) (hL : LipschitzWith L g)
    (y z : (n : ℕ) → (Fin (N n) → D) → (J → ℂ)) (a : Fin 3 → G) (n : ℕ) :
    ‖empiricalMixedMoment F D μ g y a n - empiricalMixedMoment F D μ g z a n‖ ≤
      (L : ℝ) * (∫ x : Fin (N n) → D, dist (y n x) (z n x) ∂(Measure.pi fun _ => μ)) := by
  unfold empiricalMixedMoment
  rw [empiricalPhaseFeatures_mixed,empiricalPhaseFeatures_mixed,← integral_sub Integrable.of_finite Integrable.of_finite]
  apply (norm_integral_le_integral_norm _).trans
  rw [← integral_const_mul]
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro x
  let c : ℂ := AddCircle.toCircle ((wordPhase F D n x).val a)
  change ‖c * (g (y n x) : ℂ) - c * (g (z n x) : ℂ)‖ ≤ _
  rw [← mul_sub,norm_mul,show ‖c‖ = 1 from Circle.norm_coe _,one_mul,← Complex.ofReal_sub,Complex.norm_real]
  exact hL.dist_le_mul _ _

omit [Countable G] in
theorem mixed_zero_of_approximation {U : Filter ℕ} (L : ℝ≥0) (hL : LipschitzWith L g)
    (y : (n : ℕ) → (Fin (N n) → D) → (J → ℂ)) (a : Fin 3 → G)
    (happrox : ∀ ε : ℝ, 0 < ε →
      ∃ z : (n : ℕ) → (Fin (N n) → D) → (J → ℂ),
        (∀ᶠ n in U, (∫ x : Fin (N n) → D, dist (y n x) (z n x) ∂(Measure.pi fun _ => μ)) < ε) ∧
        Tendsto (empiricalMixedMoment F D μ g z a) U (𝓝 0)) :
    Tendsto (empiricalMixedMoment F D μ g y a) U (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ : ℝ := ε / (2 * (L + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨z,hz,ht⟩ := happrox δ hδ
  filter_upwards [hz,Metric.tendsto_nhds.1 ht (ε/2) (by positivity)] with n hn hn'
  rw [dist_zero_right] at hn' ⊢
  have hδ' : (L : ℝ) * δ ≤ ε/2 := by
    dsimp [δ]
    calc
      (L : ℝ) * (ε / (2 * (L+1))) ≤ ((L : ℝ) + 1) * (ε / (2 * (L+1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε/2 := by field_simp
  calc
    _ ≤ ‖empiricalMixedMoment F D μ g y a n - empiricalMixedMoment F D μ g z a n‖ + ‖empiricalMixedMoment F D μ g z a n‖ := norm_le_norm_sub_add _ _
    _ ≤ (L : ℝ) * δ + ‖empiricalMixedMoment F D μ g z a n‖ :=
      add_le_add_left ((norm_mix_sub_le F D μ g L hL y z a n).trans
        (mul_le_mul_of_nonneg_left hn.le L.coe_nonneg)) _
    _ < ε := by linarith

#print axioms mixed_zero_of_approximation
end Green17.PhaseHaar
