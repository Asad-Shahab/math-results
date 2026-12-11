module
public import Green17.NoiseCollisionBound
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integrating finite collision events over random hash parameters. -/
public section
open scoped BigOperators
open MeasureTheory
namespace Green17
namespace HashCollisionIntegration
open Classical

variable {X Ω : Type*} [Fintype X] [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]

@[expose] noncomputable def massAt (ν : X × X → ℝ) (event : X × X → Set Ω) (g : Ω) : ℝ :=
  ∑ x, (event x).indicator (fun _ => ν x) g

theorem integrable_massAt (ν : X × X → ℝ) (event : X × X → Set Ω)
    (hmeas : ∀ x, MeasurableSet (event x)) : Integrable (massAt ν event) P := by
  unfold massAt
  exact integrable_finsetSum _ fun x _ => (integrable_const (ν x)).indicator (hmeas x)

theorem integral_massAt (ν : X × X → ℝ) (event : X × X → Set Ω)
    (hmeas : ∀ x, MeasurableSet (event x)) :
    (∫ z, massAt ν event z ∂P) = ∑ x, ν x * P.real (event x) := by
  unfold massAt
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro x _
    rw [integral_indicator_const _ (hmeas x), smul_eq_mul, mul_comm]
  · exact fun x _ => (integrable_const (ν x)).indicator (hmeas x)

/-- A convenient affine majorant for a fourth root, avoiding any Jensen
argument when passing a deterministic collision bound through expectation. -/
theorem sqrt_sqrt_le_affine (q t : ℝ) (hq : 0 ≤ q) (ht : 0 < t) :
    √(√q) ≤ t + q / t^3 := by
  let u := √(√q)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu4 : u^4 = q := by
    calc
      u^4 = (u^2)^2 := by ring
      _ = q := by rw [show u^2 = √q from Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hq]
  by_cases h : u ≤ t
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · have hh : t^3 ≤ u^3 := pow_le_pow_left₀ ht.le (le_of_lt (lt_of_not_ge h)) 3
    have hmul := mul_le_mul_of_nonneg_left hh hu
    have H : u * t^3 ≤ q := hmul.trans (by rw [← hu4]; exact Eq.le (by ring))
    exact ((le_div_iff₀ (pow_pos ht _)).2 H).trans (le_add_of_nonneg_left ht.le)

theorem integral_collision_affine
    (ν μ : X × X → ℝ) (event : X × X → Set Ω) (hmeas : ∀ x, MeasurableSet (event x))
    (C r t : ℝ) (hC : 0 ≤ C) (ht : 0 < t) (hμ : ∀ x, 0 ≤ μ x)
    (hpoint : ∀ g, massAt ν event g ≤ C * √(√(massAt μ event g)) + r) :
    (∑ x, ν x * P.real (event x)) ≤
      C * t + r + (C / t^3) * (∑ x, μ x * P.real (event x)) := by
  have hnon (g : Ω) : 0 ≤ massAt μ event g := by
    apply Finset.sum_nonneg
    intro x _
    by_cases hx : g ∈ event x <;> simp [Set.indicator,hx,hμ]
  have hpt (g : Ω) : massAt ν event g ≤ (C*t+r) + (C/t^3) * massAt μ event g := by
    have hh := mul_le_mul_of_nonneg_left (sqrt_sqrt_le_affine _ _ (hnon g) ht) hC
    apply (hpoint g).trans
    calc
      _ ≤ C * (t + massAt μ event g / t^3) + r := add_le_add_left hh r
      _ = _ := by ring
  have hiν := integrable_massAt P ν event hmeas
  have hiμ := integrable_massAt P μ event hmeas
  have h := integral_mono hiν ((integrable_const (C*t+r)).add (hiμ.const_mul (C/t^3))) hpt
  change (∫ z, massAt ν event z ∂P) ≤ (∫ z, (C*t+r) + (C/t^3) * massAt μ event z ∂P) at h
  rw [integral_add (integrable_const _) (hiμ.const_mul _), integral_const_mul,
    integral_const, integral_massAt P ν event hmeas,
    integral_massAt P μ event hmeas] at h
  simpa [Measure.real, measure_univ] using h

#print axioms integral_massAt
#print axioms integral_collision_affine

end HashCollisionIntegration
end Green17
