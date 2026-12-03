module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Gaussian Fourier smoothing and extraction of one finite frequency test. -/
public section
open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory
namespace Green17

@[expose] noncomputable def smoothPhase (t θ : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * (θ : ℂ) * Complex.I)

theorem smoothPhase_norm (t θ : ℝ) : ‖smoothPhase t θ‖ = 1 := by
  unfold smoothPhase
  rw [← Complex.ofReal_mul]
  exact Complex.norm_exp_ofReal_mul_I _

theorem smoothPhase_add (s t θ : ℝ) :
    smoothPhase (s+t) θ = smoothPhase s θ * smoothPhase t θ := by
  unfold smoothPhase
  rw [Complex.ofReal_add, add_mul, add_mul, Complex.exp_add]

theorem smoothPhase_integrable (v : ℝ≥0) (t : ℝ) :
    Integrable (smoothPhase t) (gaussianReal 0 v) := by
  refine (integrable_const (1 : ℝ)).mono ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold smoothPhase
    fun_prop
  · exact Filter.Eventually.of_forall fun θ => by simp [smoothPhase_norm]

/-- The centered Gaussian of variance twice the damping parameter realizes
the Gaussian damping factor as a character average. -/
theorem integral_smoothPhase (η : ℝ≥0) (t : ℝ) :
    (∫ θ, smoothPhase t θ ∂(gaussianReal 0 (2*η))) =
      (Real.exp (-(η : ℝ)*t^2) : ℂ) := by
  change (∫ θ : ℝ, Complex.exp ((t : ℂ) * (θ : ℂ) * Complex.I) ∂_) = _
  rw [← charFun_apply_real, charFun_gaussianReal, Complex.ofReal_exp]
  congr 1
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_zero, mul_zero]
  ring

/-- Interchange finite word expectation with the Gaussian frequency integral. -/
theorem integral_sum_smoothPhase {Z : Type*} [Fintype Z]
    (η : ℝ≥0) (c : Z → ℂ) (t : Z → ℝ) :
    (∫ θ, (∑ z, c z * smoothPhase (t z) θ) ∂(gaussianReal 0 (2*η))) =
      ∑ z, c z * (Real.exp (-(η : ℝ)*(t z)^2) : ℂ) := by
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro z _
    rw [integral_const_mul, integral_smoothPhase]
  · intro z _
    exact (smoothPhase_integrable (2*η) (t z)).const_mul _

/-- Any threshold strictly below the smoothed amplitude is attained by a
single unsmoothed frequency. Guarded arrays use zero coefficients off support. -/
theorem exists_frequency_of_damped_gt {Z : Type*} [Fintype Z]
    (η : ℝ≥0) (c : Z → ℂ) (t : Z → ℝ) (δ : ℝ)
    (hδ : δ < ‖∑ z, c z * (Real.exp (-(η : ℝ)*(t z)^2) : ℂ)‖) :
    ∃ θ : ℝ, δ < ‖∑ z, c z * smoothPhase (t z) θ‖ := by
  by_contra h
  push Not at h
  have hh := norm_integral_le_of_norm_le_const
    (μ := gaussianReal 0 (2*η)) (Filter.Eventually.of_forall h)
  rw [integral_sum_smoothPhase] at hh
  have hmass : (gaussianReal 0 (2*η)).real Set.univ = 1 := by simp
  rw [hmass, mul_one] at hh
  exact not_le_of_gt hδ hh

/-- Completing the square for the amplitude of the log-Gaussian smoothing. -/
theorem gaussian_smoothedAmplitude (η : ℝ) (hη : 0 < η) (t : ℝ) :
    Real.exp t * Real.exp (-η*t^2) =
      Real.exp (1 / (4*η)) * Real.exp (-η*(t-1/(2*η))^2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  ring

/-- The common phase shift from completing the square can be discarded
when extracting the magnitude of a product-frequency correlation. -/
theorem exists_frequency_of_logGaussian_gt {Z : Type*} [Fintype Z]
    (η : ℝ≥0) (hη : 0 < (η : ℝ)) (c : Z → ℂ) (t : Z → ℝ) (δ : ℝ)
    (h : δ * Real.exp (1/(4*(η : ℝ))) <
      ‖∑ z, c z * ((Real.exp (t z) * Real.exp (-(η : ℝ)*(t z)^2) : ℝ) : ℂ)‖) :
    ∃ θ : ℝ, δ < ‖∑ z, c z * smoothPhase (t z) θ‖ := by
  let K := Real.exp (1/(4*(η : ℝ)))
  let a := 1/(2*(η : ℝ))
  have hK : 0 < K := Real.exp_pos _
  have hscaled :
      (∑ z, c z * ((Real.exp (t z) * Real.exp (-(η : ℝ)*(t z)^2) : ℝ) : ℂ)) =
        (K : ℂ) * ∑ z, c z * (Real.exp (-(η : ℝ)*(t z-a)^2) : ℂ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [gaussian_smoothedAmplitude _ hη]
    change c z * ((K * Real.exp (-(η : ℝ)*(t z-a)^2) : ℝ) : ℂ) = _
    simp only [Complex.ofReal_mul]
    ring
  rw [hscaled, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK] at h
  obtain ⟨θ,hθ⟩ := exists_frequency_of_damped_gt η c (fun z => t z-a) δ
    ((mul_lt_mul_iff_right₀ hK).mp (by simpa only [mul_comm K] using h))
  refine ⟨θ,?_⟩
  have hshift :
      (∑ z, c z * smoothPhase (t z-a) θ) =
        smoothPhase (-a) θ * ∑ z, c z * smoothPhase (t z) θ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [sub_eq_add_neg, smoothPhase_add]
    ring
  rw [hshift, norm_mul, smoothPhase_norm, one_mul] at hθ
  exact hθ

/-- Multiplicativity of the phase on a finite sum. -/
theorem smoothPhase_sum {I : Type*} (m : Finset I) (t : I → ℝ) (θ : ℝ) :
    smoothPhase (∑ i ∈ m, t i) θ = ∏ i ∈ m, smoothPhase (t i) θ := by
  classical
  induction m using Finset.induction_on with
  | empty => simp [smoothPhase]
  | insert i m hi ih => simp only [Finset.sum_insert hi, Finset.prod_insert hi, smoothPhase_add, ih]

/-- Removing the zero-modulus coordinates agrees with a single guard at the
product level, including when a zero is present. -/
theorem prod_logGaussianPhase {I : Type*} [Fintype I] (r : I → ℝ) (u : I → ℂ)
    (hr : ∀ i, 0 ≤ r i) (θ : ℝ) :
    (∏ i, if 0 < r i then u i * smoothPhase (Real.log (r i)) θ else 0) =
      if 0 < ∏ i, r i then (∏ i, u i) * smoothPhase (Real.log (∏ i, r i)) θ else 0 := by
  classical
  by_cases h : ∀ i, 0 < r i
  · rw [ite_eq_left (Finset.prod_pos fun i _ => h i), Real.log_prod (fun i _ => (h i).ne'),
      smoothPhase_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => ite_eq_left (h i))
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have hzero : r i = 0 := le_antisymm hi (hr i)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hzero]),
      Finset.prod_eq_zero (Finset.mem_univ i) hzero]
    simp

/-- The log-Gaussian smoothed product amplitude is exactly a Gaussian
mixture of coordinatewise bounded phase products, including zero factors. -/
theorem smoothedProductAmplitude_eq_integral {I : Type*} [Fintype I]
    (η : ℝ≥0) (hη : 0 < (η : ℝ)) (r : I → ℝ) (u : I → ℂ) (hr : ∀ i, 0 ≤ r i) :
    (∏ i, u i) * (((∏ i, r i) * Real.exp (-(η : ℝ)*(Real.log (∏ i, r i))^2) : ℝ) : ℂ) =
      (Real.exp (1/(4*(η : ℝ))) : ℂ) *
      ∫ θ, smoothPhase (-(1/(2*(η : ℝ)))) θ *
        (∏ i, if 0 < r i then u i * smoothPhase (Real.log (r i)) θ else 0) ∂(gaussianReal 0 (2*η)) := by
  simp_rw [prod_logGaussianPhase r u hr]
  let R := ∏ i, r i
  by_cases hR : 0 < R
  · have hR' : 0 < ∏ i, r i := hR
    simp only [ite_eq_left hR']
    have hshift (θ : ℝ) :
        smoothPhase (-(1/(2*(η : ℝ)))) θ *
          ((∏ i, u i) * smoothPhase (Real.log R) θ) =
        (∏ i, u i) * smoothPhase (Real.log R-1/(2*(η : ℝ))) θ := by
      rw [sub_eq_add_neg, smoothPhase_add]
      ring
    change (∏ i, u i) * ((R * Real.exp (-(η : ℝ)*(Real.log R)^2) : ℝ) : ℂ) = _
    dsimp [R] at hshift
    simp_rw [hshift]
    rw [integral_const_mul, integral_smoothPhase]
    have hs := gaussian_smoothedAmplitude (η : ℝ) hη (Real.log R)
    rw [Real.exp_log hR] at hs
    rw [hs, Complex.ofReal_mul]
    ring
  · have hzero : R = 0 := le_antisymm (le_of_not_gt hR) (Finset.prod_nonneg fun i _ => hr i)
    change (∏ i, u i) * ((R * Real.exp (-(η : ℝ)*(Real.log R)^2) : ℝ) : ℂ) = _
    simp [hzero, show (∏ i, r i) = 0 from hzero]

end Green17
#print axioms Green17.integral_smoothPhase
#print axioms Green17.integral_sum_smoothPhase
#print axioms Green17.exists_frequency_of_damped_gt
#print axioms Green17.gaussian_smoothedAmplitude
#print axioms Green17.exists_frequency_of_logGaussian_gt
#print axioms Green17.prod_logGaussianPhase
#print axioms Green17.smoothedProductAmplitude_eq_integral
