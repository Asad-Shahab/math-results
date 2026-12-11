module
public import Green17.FiniteRawWeakMixing

public section
open MeasureTheory Filter
open scoped BigOperators Topology BoundedContinuousFunction
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {I Ω₀ J A : Type*} [MeasurableSpace Ω₀] [Fintype J] [DecidableEq J]
variable {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
variable (U : Filter I) (ν : ∀ i, ProbabilityMeasure (Ω i)) (ν₀ : ProbabilityMeasure Ω₀)
variable (f : ∀ i, ℕ → Ω i →₂[(ν i : Measure (Ω i))] ℝ)
variable (g : ℕ → Ω₀ →₂[(ν₀ : Measure Ω₀)] ℝ)

theorem countableSlice_vector_tendsto (e : J ↪ ℕ) (R : ℕ → ℝ) (hR : ∀ i j, ‖f i j‖ ≤ R j)
    (h : ∀ (s : Finset ℕ) (c : ℕ → ℝ), Tendsto
      (fun i => ∫ x, smoothPhase 1 ((∑ j ∈ s, c j • f i j) x) ∂(ν i : Measure (Ω i))) U
      (𝓝 (∫ x, smoothPhase 1 ((∑ j ∈ s, c j • g j) x) ∂(ν₀ : Measure Ω₀)))) :
    Tendsto (fun i => lpVectorLaw (ν i : Measure (Ω i)) (fun j => f i (e j))) U
      (𝓝 (lpVectorLaw (ν₀ : Measure Ω₀) (fun j => g (e j)))) := by
  classical
  refine lpVectorLaw_tendsto U ν ν₀ _ _ (∑ j : J, (R (e j))^2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun i => ?_) ?_
  · exact Finset.sum_le_sum fun j _ => by
      exact pow_le_pow_left₀ (norm_nonneg _) (hR i (e j)) 2
  · intro c
    let v : ℕ → ℝ := Function.extend e c 0
    have hv : ∀ j, v (e j) = c j := fun j => e.injective.extend_apply _ _ _
    have H := h (Finset.univ.map e) v
    simp only [Finset.sum_map,hv] at H
    exact H

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- A finite head can be replaced by any discrete distribution whilst keeping
the identified empirical weak limit of all selected Gaussian coefficients. -/
theorem countableSlice_finiteRaw_tendsto (e : J ↪ ℕ) (R : ℕ → ℝ) (hR : ∀ i j, ‖f i j‖ ≤ R j)
    (h : ∀ (s : Finset ℕ) (c : ℕ → ℝ), Tendsto
      (fun i => ∫ x, smoothPhase 1 ((∑ j ∈ s, c j • f i j) x) ∂(ν i : Measure (Ω i))) U
      (𝓝 (∫ x, smoothPhase 1 ((∑ j ∈ s, c j • g j) x) ∂(ν₀ : Measure Ω₀))))
    (μ : Measure A) [IsProbabilityMeasure μ] (φ : A → EuclideanSpace ℝ J →ᵇ ℂ) :
    Tendsto (fun i => ∫ z : A × EuclideanSpace ℝ J, φ z.1 z.2
      ∂μ.prod (lpVectorLaw (ν i : Measure (Ω i)) (fun j => f i (e j)) : Measure _)) U
      (𝓝 (∫ z : A × EuclideanSpace ℝ J, φ z.1 z.2
        ∂μ.prod (lpVectorLaw (ν₀ : Measure Ω₀) (fun j => g (e j)) : Measure _))) :=
  finiteRaw_product_test_tendsto _ μ _ _ (countableSlice_vector_tendsto U ν ν₀ f g e R hR h) φ

/-- Form for literal experimental integrations; no global measurability of
arbitrary chosen representatives of the L² coordinates is required. -/
theorem countableSlice_finiteRaw_integral_tendsto (e : J ↪ ℕ) (R : ℕ → ℝ)
    (hR : ∀ i j, ‖f i j‖ ≤ R j)
    (h : ∀ (s : Finset ℕ) (c : ℕ → ℝ), Tendsto
      (fun i => ∫ x, smoothPhase 1 ((∑ j ∈ s, c j • f i j) x) ∂(ν i : Measure (Ω i))) U
      (𝓝 (∫ x, smoothPhase 1 ((∑ j ∈ s, c j • g j) x) ∂(ν₀ : Measure Ω₀))))
    (μ : Measure A) [IsProbabilityMeasure μ] (φ : A → EuclideanSpace ℝ J →ᵇ ℂ) :
    Tendsto (fun i => ∫ a, ∫ x, φ a (lpVectorRead (ν i : Measure (Ω i))
      (fun j => f i (e j)) x) ∂(ν i : Measure (Ω i)) ∂μ) U
      (𝓝 (∫ a, ∫ x, φ a (lpVectorRead (ν₀ : Measure Ω₀)
        (fun j => g (e j)) x) ∂(ν₀ : Measure Ω₀) ∂μ)) := by
  have hv := countableSlice_vector_tendsto U ν ν₀ f g e R hR h
  simp_rw [integral_fintype (Integrable.of_finite : Integrable (fun a : A => ∫ x,
    φ a (lpVectorRead (ν₀ : Measure Ω₀) (fun j => g (e j)) x) ∂(ν₀ : Measure Ω₀)) μ)]
  have he (i : I) := integral_fintype (Integrable.of_finite :
      Integrable (fun a : A => ∫ x, φ a (lpVectorRead (ν i : Measure (Ω i))
        (fun j => f i (e j)) x) ∂(ν i : Measure (Ω i))) μ)
  simp_rw [he]
  apply tendsto_finsetSum
  intro a _
  apply Tendsto.const_smul
  have H := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hv (φ a)
  have hmap (i : I) :
      (∫ x, φ a x ∂(lpVectorLaw (ν i : Measure (Ω i)) (fun j => f i (e j)) : Measure _)) =
      (∫ x, φ a (lpVectorRead (ν i : Measure (Ω i)) (fun j => f i (e j)) x) ∂(ν i : Measure (Ω i))) :=
    integral_map (aemeasurable_lpVectorRead _ _) (φ a).continuous.measurable.aestronglyMeasurable
  have hmap₀ :
      (∫ x, φ a x ∂(lpVectorLaw (ν₀ : Measure Ω₀) (fun j => g (e j)) : Measure _)) =
      (∫ x, φ a (lpVectorRead (ν₀ : Measure Ω₀) (fun j => g (e j)) x) ∂(ν₀ : Measure Ω₀)) :=
    integral_map (aemeasurable_lpVectorRead _ _) (φ a).continuous.measurable.aestronglyMeasurable
  simpa only [hmap,hmap₀] using H

#print axioms countableSlice_finiteRaw_integral_tendsto
#print axioms countableSlice_vector_tendsto
#print axioms countableSlice_finiteRaw_tendsto
end Green17.PhaseHaar
