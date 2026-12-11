module
public import Green17.JointHybridInfluence

public section
open MeasureTheory
open scoped BigOperators
namespace Green17

theorem abs_three_sum_cube_le (a b c : ℝ) :
    |a+b+c|^3 ≤ 27*(|a|^3+|b|^3+|c|^3) := by
  let m := max |a| (max |b| |c|)
  have ha : |a| ≤ m := le_max_left _ _
  have hb : |b| ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hc : |c| ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hu : |a+b+c| ≤ 3*m := by
    refine (abs_add_le (a+b) c).trans ?_
    linarith [abs_add_le a b]
  have hm : m^3 ≤ |a|^3+|b|^3+|c|^3 := by
    dsimp [m]
    by_cases h : |a| ≤ max |b| |c|
    · rw [max_eq_right h]
      by_cases hbc : |b| ≤ |c|
      · rw [max_eq_right hbc]
        linarith [show 0 ≤ |a|^3 by positivity, show 0 ≤ |b|^3 by positivity]
      · rw [max_eq_left (le_of_not_ge hbc)]
        linarith [show 0 ≤ |a|^3 by positivity, show 0 ≤ |c|^3 by positivity]
    · rw [max_eq_left (le_of_not_ge h)]
      linarith [show 0 ≤ |b|^3 by positivity, show 0 ≤ |c|^3 by positivity]
  calc
    _ ≤ (3*m)^3 := pow_le_pow_left₀ (abs_nonneg _) hu 3
    _ = 27*m^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by norm_num)

theorem integral_abs_three_sum_cube_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a b c : X → ℝ) (hm : AEStronglyMeasurable (fun x => |a x+b x+c x|^3) μ)
    (ha : Integrable (fun x => |a x|^3) μ)
    (hb : Integrable (fun x => |b x|^3) μ)
    (hc : Integrable (fun x => |c x|^3) μ) :
    (∫ x, |a x+b x+c x|^3 ∂μ) ≤
      27*((∫ x, |a x|^3 ∂μ)+(∫ x, |b x|^3 ∂μ)+(∫ x, |c x|^3 ∂μ)) := by
  have hdom : ∀ᵐ x ∂μ, ‖|a x+b x+c x|^3‖ ≤ 27*(|a x|^3+|b x|^3+|c x|^3) := by
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact abs_three_sum_cube_le _ _ _
  have hsum := ((ha.add hb).add hc).const_mul 27
  have ht := hsum.mono' hm hdom
  calc
    _ ≤ ∫ x, 27*(|a x|^3+|b x|^3+|c x|^3) ∂μ :=
      integral_mono_ae ht hsum (Filter.Eventually.of_forall fun x => abs_three_sum_cube_le _ _ _)
    _ = _ := by
      rw [integral_const_mul]
      exact congrArg (fun t : ℝ => 27*t) <| (integral_add (ha.add hb) hc).trans <|
        congrArg (fun t : ℝ => t + ∫ x, |c x|^3 ∂μ) (integral_add ha hb)

namespace PhaseHaar

theorem jointHybrid_active_sum_third {n : ℕ} (b : Fin n → Bool)
    (c : Fin 3 → (Fin n → Fin 3) → ℝ) (i : Fin n) (d : ℕ)
    (hc : ∀ j k, d < varyingDegree k → c j k = 0) :
    (∫ x, |∑ j, jointHybridPolynomial b j (activeModeCoeffs (c j) i) x|^3 ∂jointHybridLaw b) ≤
      (27*36^(2*d):ℝ) * ∑ j, modeInfluence (c j) i * Real.sqrt (modeInfluence (c j) i) := by
  let v := fun j : Fin 3 => jointHybridPolynomial b j (activeModeCoeffs (c j) i)
  have hi (j : Fin 3) : Integrable (v j) (jointHybridLaw b) := by
    simpa only [pow_one, v] using jointHybridPolynomial_integrable_pow b j
      (activeModeCoeffs (c j) i) 1
  have hi₃ (j : Fin 3) : Integrable (fun x => |v j x|^3) (jointHybridLaw b) := by
    simpa only [Real.norm_eq_abs, ← abs_pow, v] using
      (jointHybridPolynomial_integrable_pow b j (activeModeCoeffs (c j) i) 3).norm
  have hm : AEStronglyMeasurable (fun x => |v 0 x+v 1 x+v 2 x|^3) (jointHybridLaw b) :=
    (((hi 0).add (hi 1)).add (hi 2)).abs.aestronglyMeasurable.pow 3
  have hv := integral_abs_three_sum_cube_le (v 0) (v 1) (v 2) hm (hi₃ 0) (hi₃ 1) (hi₃ 2)
  simp only [Fin.sum_univ_three]
  refine hv.trans ?_
  have he (j : Fin 3) := jointHybridPolynomial_active_third b j (c j) i d (hc j)
  nlinarith only [he 0, he 1, he 2]

theorem jointHybrid_active_sum_third_integrable {n : ℕ} (b : Fin n → Bool)
    (c : Fin 3 → (Fin n → Fin 3) → ℝ) (i : Fin n) :
    Integrable (fun x => |∑ j, jointHybridPolynomial b j (activeModeCoeffs (c j) i) x|^3)
      (jointHybridLaw b) := by
  let v := fun j : Fin 3 => jointHybridPolynomial b j (activeModeCoeffs (c j) i)
  have hi (j : Fin 3) : Integrable (v j) (jointHybridLaw b) := by
    simpa only [pow_one, v] using jointHybridPolynomial_integrable_pow b j
      (activeModeCoeffs (c j) i) 1
  have hi₃ (j : Fin 3) : Integrable (fun x => |v j x|^3) (jointHybridLaw b) := by
    simpa only [Real.norm_eq_abs, ← abs_pow, v] using
      (jointHybridPolynomial_integrable_pow b j (activeModeCoeffs (c j) i) 3).norm
  have hm : AEStronglyMeasurable (fun x => |v 0 x + v 1 x + v 2 x|^3) (jointHybridLaw b) :=
    (((hi 0).add (hi 1)).add (hi 2)).abs.aestronglyMeasurable.pow 3
  have hsum := (((hi₃ 0).add (hi₃ 1)).add (hi₃ 2)).const_mul 27
  have hh := hsum.mono' hm (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact abs_three_sum_cube_le (v 0 x) (v 1 x) (v 2 x))
  simpa only [Fin.sum_univ_three, v] using hh

#print axioms jointHybrid_active_sum_third
end PhaseHaar
end Green17
