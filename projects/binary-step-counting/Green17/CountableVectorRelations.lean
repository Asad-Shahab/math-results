module
public import Green17.WeakExactRelations

public section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace Green17.SymmetricChaos

variable {I Ω₀ J : Type*} [MeasurableSpace Ω₀] [Fintype J] [DecidableEq J]
variable {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
variable (U : Filter I) (ν : ∀ i, ProbabilityMeasure (Ω i)) (ν₀ : ProbabilityMeasure Ω₀)
variable (f : ∀ i, ℕ → Ω i →₂[(ν i : Measure (Ω i))] ℝ)
variable (g : ℕ → Ω₀ →₂[(ν₀ : Measure Ω₀)] ℝ)

theorem group_finite_coefficients {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (e : J → ℕ) (γ : J → ℝ) (x : ℕ → M) :
    (∑ j, γ j • x (e j)) = ∑ r ∈ Finset.univ.image e,
      (∑ j ∈ Finset.univ.filter (fun j => e j = r), γ j) • x r := by
  classical
  simp_rw [Finset.sum_smul]
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := Finset.univ.image e) (fun j _ => Finset.mem_image_of_mem e (Finset.mem_univ j))
    (fun j => γ j • x (e j))]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro j hj
  rw [(Finset.mem_filter.1 hj).2]

theorem countableVectorLaw_tendsto (e : J → ℕ) (R : ℕ → ℝ) (hR : ∀ i j, ‖f i j‖ ≤ R j)
    (h : ∀ (s : Finset ℕ) (c : ℕ → ℝ), Tendsto
      (fun i => ∫ x, smoothPhase 1 ((∑ j ∈ s, c j • f i j) x) ∂(ν i : Measure (Ω i))) U
      (𝓝 (∫ x, smoothPhase 1 ((∑ j ∈ s, c j • g j) x) ∂(ν₀ : Measure Ω₀)))) :
    Tendsto (fun i => lpVectorLaw (ν i : Measure (Ω i)) (fun j => f i (e j))) U
      (𝓝 (lpVectorLaw (ν₀ : Measure Ω₀) (fun j => g (e j)))) := by
  classical
  refine lpVectorLaw_tendsto U ν ν₀ _ _ (∑ j : J, (R (e j))^2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun i => ?_) ?_
  · exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hR i (e j)) 2
  · intro γ
    simp_rw [group_finite_coefficients e γ]
    exact h (Finset.univ.image e) _

/-- Finite relations between many observations may use repeated coordinate indices. -/
theorem countableVector_relation_ae [U.NeBot] (e : J → ℕ)
    (R : ℕ → ℝ) (hR : ∀ i j, ‖f i j‖ ≤ R j)
    (h : ∀ (s : Finset ℕ) (c : ℕ → ℝ), Tendsto
      (fun i => ∫ x, smoothPhase 1 ((∑ j ∈ s, c j • f i j) x) ∂(ν i : Measure (Ω i))) U
      (𝓝 (∫ x, smoothPhase 1 ((∑ j ∈ s, c j • g j) x) ∂(ν₀ : Measure Ω₀))))
    (φ : EuclideanSpace ℝ J → ℝ) (hφ : Continuous φ)
    (he : ∀ᶠ i in U, φ ∘ lpVectorRead (ν i : Measure (Ω i)) (fun j => f i (e j))
       =ᵐ[(ν i : Measure (Ω i))] 0) :
    φ ∘ lpVectorRead (ν₀ : Measure Ω₀) (fun j => g (e j)) =ᵐ[(ν₀ : Measure Ω₀)] 0 := by
  have hv := countableVectorLaw_tendsto U ν ν₀ f g e R hR h
  have hMeas : MeasurableSet {x | φ x = 0} := measurableSet_eq_fun hφ.measurable measurable_const
  have H := weakLimit_continuous_zero_ae U _ _ hv φ hφ (by
    filter_upwards [he] with i hi
    exact (ae_map_iff (aemeasurable_lpVectorRead _ _) hMeas).2 hi)
  exact ae_of_ae_map (aemeasurable_lpVectorRead _ _) H

#print axioms countableVector_relation_ae
end Green17.SymmetricChaos
