module
public import Green17.OscillatoryTaylor
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17

theorem oscillatoryTaylor_as_monomials (n : ℕ) (x : ℝ) :
    oscillatoryTaylor n ((x:ℂ)*Complex.I) =
      ∑ k ∈ Finset.range (n+1), (Complex.I^k/(k.factorial:ℂ)) * (x^k:ℝ) := by
  unfold oscillatoryTaylor
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_pow, Complex.ofReal_pow]
  ring

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem oscillatoryTaylor_integrable (f : X → ℝ)
    (h : ∀ k : ℕ, Integrable (fun x => (f x)^k) μ) (n : ℕ) :
    Integrable (fun x => oscillatoryTaylor n ((f x:ℂ)*Complex.I)) μ := by
  simp_rw [oscillatoryTaylor_as_monomials]
  exact integrable_finsetSum _ (fun k _ => (h k).ofReal.const_mul _)

theorem oscillatoryTaylor_integral (f : X → ℝ)
    (h : ∀ k : ℕ, Integrable (fun x => (f x)^k) μ) (n : ℕ) :
    (∫ x, oscillatoryTaylor n ((f x:ℂ)*Complex.I) ∂μ) =
      ∑ k ∈ Finset.range (n+1),
        (Complex.I^k/(k.factorial:ℂ)) * Complex.ofReal (∫ x, (f x)^k ∂μ) := by
  simp_rw [oscillatoryTaylor_as_monomials]
  rw [integral_finsetSum _ (fun k _ => (h k).ofReal.const_mul _)]
  simp_rw [integral_const_mul, integral_complex_ofReal]

theorem phaseIntegral_taylor_error [IsProbabilityMeasure μ] (f : X → ℝ)
    (h : ∀ k : ℕ, Integrable (fun x => (f x)^k) μ) (n : ℕ) (hen : Even (n+1)) :
    ‖(∫ x, smoothPhase 1 (f x) ∂μ) - ∫ x, oscillatoryTaylor n ((f x:ℂ)*Complex.I) ∂μ‖ ≤
      (∫ x, (f x)^(n+1) ∂μ) / (n.factorial:ℝ) := by
  have hr : Integrable (fun x => oscillatoryTaylor n ((f x:ℂ)*Complex.I)) μ :=
    oscillatoryTaylor_integrable f h n
  have hm : Integrable f μ := by simpa only [pow_one] using h 1
  have hct : Continuous (smoothPhase 1) := by
    unfold smoothPhase
    change Continuous (fun x : ℝ => Complex.exp ((1:ℂ) * Complex.ofRealCLM x * Complex.I))
    fun_prop
  have hl : Integrable (fun x => smoothPhase 1 (f x)) μ :=
    Integrable.of_bound (hct.comp_aestronglyMeasurable hm.aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun _ => (smoothPhase_norm _ _).le)
  have hi : Integrable (fun x => (f x)^(n+1) / (n.factorial:ℝ)) μ :=
    (h (n+1)).div_const _
  rw [← integral_sub hl hr, ← integral_div]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (hl.sub hr).norm hi (Filter.Eventually.of_forall fun x => ?_))
  simpa only [hen.pow_abs] using oscillatoryTaylor_bound n (f x)

/-- Ordinary moments imply convergence of all scalar characteristic tests
when the limiting even moments satisfy the exponential Taylor-tail bound. -/
theorem tendsto_phase_integral_of_moments
    {I : Type*} {l : Filter I} (α : I → Type*) [∀ i, MeasurableSpace (α i)]
    (ρ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ρ i)]
    (f : ∀ i, α i → ℝ) [IsProbabilityMeasure μ] (g : X → ℝ)
    (hpf : ∀ (i : I) (k : ℕ), Integrable (fun x => (f i x)^k) (ρ i))
    (hpg : ∀ k : ℕ, Integrable (fun x => (g x)^k) μ)
    (hm : ∀ k : ℕ, Tendsto (fun i => ∫ x, (f i x)^k ∂ρ i) l
      (𝓝 (∫ x, (g x)^k ∂μ)))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, Even (n+1) ∧ (∫ x, (g x)^(n+1) ∂μ)/(n.factorial:ℝ) < ε) :
    Tendsto (fun i => ∫ x, smoothPhase 1 (f i x) ∂ρ i) l
      (𝓝 (∫ x, smoothPhase 1 (g x) ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n,hen,herr⟩ := ht (ε/4) (by positivity)
  let P (i : I) := ∫ x, oscillatoryTaylor n ((f i x:ℂ)*Complex.I) ∂ρ i
  let Q := ∫ x, oscillatoryTaylor n ((g x:ℂ)*Complex.I) ∂μ
  have hp : Tendsto P l (𝓝 Q) := by
    change Tendsto (fun i => ∫ x, oscillatoryTaylor n ((f i x:ℂ)*Complex.I) ∂ρ i) l
      (𝓝 (∫ x, oscillatoryTaylor n ((g x:ℂ)*Complex.I) ∂μ))
    simp_rw [oscillatoryTaylor_integral _ (hpf _) n]
    rw [oscillatoryTaylor_integral g hpg n]
    exact tendsto_finsetSum _ (fun k _ =>
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (hm k)).const_mul _)
  have he : Tendsto (fun i => (∫ x, (f i x)^(n+1) ∂ρ i)/(n.factorial:ℝ)) l
      (𝓝 ((∫ x, (g x)^(n+1) ∂μ)/(n.factorial:ℝ))) :=
    (hm (n+1)).div_const _
  have he' := (tendsto_order.1 he).2 (ε/3) (by linarith)
  have hp' := Metric.tendsto_nhds.1 hp (ε/3) (by positivity)
  filter_upwards [he',hp'] with i hei hpi
  rw [dist_eq_norm]
  have ha := phaseIntegral_taylor_error (f i) (hpf i) n hen
  have hb := phaseIntegral_taylor_error g hpg n hen
  let Z := ∫ x, smoothPhase 1 (f i x) ∂ρ i
  let W := ∫ x, smoothPhase 1 (g x) ∂μ
  change ‖Z-W‖ < ε
  have hh : ‖Z-W‖ ≤ ‖Z-P i‖ + ‖P i-Q‖ + ‖W-Q‖ := by
    have h₀ : Z-W = ((Z-P i)+(P i-Q))+(Q-W) := by abel
    rw [h₀]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (by rw [norm_sub_rev]))
  rw [dist_eq_norm] at hpi
  linarith

#print axioms tendsto_phase_integral_of_moments
end Green17
