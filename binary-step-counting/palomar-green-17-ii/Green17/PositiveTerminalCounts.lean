module
public import Green17.TerminalCompleteHitting

public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Green17.PrefixHitting

/-- Converting measurable same-set hitting into strictly positive
three-role expectation. This accepts any measurable [0,1] test. -/
theorem tripleIntegral_pos_of_sameSet {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (Y : Fin 3 → Ω → A) (hY : ∀ j, Measurable (Y j))
    (hHit : ∀ Q : Set A, MeasurableSet Q → 0 < μ Q →
      0 < ν {ω | ∀ j, Y j ω ∈ Q})
    (f : A → ℝ) (hf : Measurable f) (h01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hp : 0 < ∫ x, f x ∂μ) :
    0 < ∫ x, f (Y 0 x) * f (Y 1 x) * f (Y 2 x) ∂ν := by
  have hbound (x : A) : ‖f x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (h01 x).1]
    exact (h01 x).2
  have hi : Integrable f μ :=
    (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (.of_forall hbound)
  let D : Set A := {x | 0 < f x}
  have hD : MeasurableSet D := measurableSet_lt measurable_const hf
  have hSupp : Function.support f = D := by
    ext x
    exact ⟨fun h => lt_of_le_of_ne (h01 x).1 (Ne.symm h), fun h => ne_of_gt h⟩
  have hpD : 0 < μ D := by
    rw [← hSupp]
    exact (integral_pos_iff_support_of_nonneg (fun x => (h01 x).1) hi).mp hp
  let P (ω : Ω) := f (Y 0 ω) * f (Y 1 ω) * f (Y 2 ω)
  have hP : Measurable P := ((hf.comp (hY 0)).mul (hf.comp (hY 1))).mul (hf.comp (hY 2))
  have hP0 (ω : Ω) : 0 ≤ P ω :=
    mul_nonneg (mul_nonneg (h01 _).1 (h01 _).1) (h01 _).1
  have hP1 (ω : Ω) : ‖P ω‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hP0 ω)]
    exact (mul_le_mul (mul_le_mul (h01 _).2 (h01 _).2 (h01 _).1 zero_le_one)
      (h01 _).2 (h01 _).1 (by positivity)).trans_eq (by norm_num)
  have hPi : Integrable P ν :=
    (integrable_const (1:ℝ)).mono' hP.aestronglyMeasurable (.of_forall hP1)
  apply (integral_pos_iff_support_of_nonneg hP0 hPi).2
  apply (hHit D hD hpD).trans_le (measure_mono ?_)
  intro x hx
  exact (mul_pos (mul_pos (hx 0) (hx 1)) (hx 2)).ne'

#print axioms tripleIntegral_pos_of_sameSet
end Green17.PrefixHitting
