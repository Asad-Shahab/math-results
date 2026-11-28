module
public import Green17.HermiteWickProduct
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic.FunProp
public section
open Polynomial MeasureTheory ProbabilityTheory Filter Real
open scoped Topology BigOperators
namespace Green17.HermiteGaussian
@[expose] noncomputable def w (x : ℝ) := Real.exp (-(1/2:ℝ) * x^2)
@[expose] noncomputable def H (n : ℕ) (x : ℝ) : ℝ := aeval x (hermite n)
theorem integrable_poly_weight (p : ℝ[X]) : Integrable fun x => p.eval x * w x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have he : (fun x => (p+q).eval x * w x) =
        (fun x => p.eval x * w x) + (fun x => q.eval x * w x) := by
      funext x
      change (p+q).eval x * w x = p.eval x * w x + q.eval x * w x
      rw [eval_add, add_mul]
    rw [he]
    exact hp.add hq
  | monomial n c =>
    have h : Integrable fun x : ℝ => x^n * w x := by
      simpa only [w, Real.rpow_natCast] using
        (integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (s := n) (by norm_num) (lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (Nat.cast_nonneg n)))
    simpa only [eval_monomial,mul_assoc] using h.const_mul c
theorem tendsto_poly_weight (p : ℝ[X]) :
    Tendsto (fun x => p.eval x * w x) (cocompact ℝ) (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [eval_add, add_mul, zero_add] using hp.add hq
  | monomial n c =>
    have h : Tendsto (fun x : ℝ => x^n * w x) (cocompact ℝ) (𝓝 0) := by
      apply squeeze_zero_norm (a := fun x : ℝ => |x|^n * w x)
      · intro x
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (show 0 ≤ w x from (Real.exp_pos _).le)]
      · simpa only [w,Real.rpow_natCast] using
          (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1/2) (by norm_num) n)
    simpa only [eval_monomial,mul_assoc,mul_zero] using (tendsto_const_nhds (x := c)).mul h
theorem H_eval_map (n : ℕ) (x : ℝ) :
    H n x = ((hermite n).map (Int.castRingHom ℝ)).eval x := by
  rw [H,aeval_def, eval₂_eq_eval_map]
  rfl
theorem integrable_H_weight (n : ℕ) : Integrable fun x => H n x * w x := by
  simp_rw [H_eval_map]
  exact integrable_poly_weight _
theorem hasDerivAt_H_weight (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => H n y * w y) (-(H (n+1) x * w x)) x := by
  have hw : HasDerivAt w (-x * w x) x := by
    have hi := (hasDerivAt_id x).pow 2 |>.const_mul (-(1/2:ℝ))
    convert hi.exp using 1
    · rfl
    · simp [w]; ring
  have h := ((hermite n).hasDerivAt_aeval x).mul hw
  convert h using 1
  · rfl
  change -(aeval x (hermite (n+1)) * w x) = _
  rw [← HermiteWick.raise_hermite, HermiteWick.raise_apply]
  simp only [map_sub,map_mul,aeval_X]
  change -((x * aeval x (hermite n) - aeval x (derivative (hermite n))) * w x) = _
  change _ = aeval x (derivative (hermite n)) * w x + aeval x (hermite n) * (-x * w x)
  ring
theorem integral_H_succ_weight (n : ℕ) : (∫ x, H (n+1) x * w x) = 0 := by
  have hlim : Tendsto (fun x => H n x * w x) (cocompact ℝ) (𝓝 0) := by
    simp_rw [H_eval_map]
    exact tendsto_poly_weight _
  rw [cocompact_eq_atBot_atTop] at hlim
  have h := integral_of_hasDerivAt_of_tendsto (hasDerivAt_H_weight n)
    (integrable_H_weight (n+1)).neg (hlim.mono_left le_sup_left) (hlim.mono_left le_sup_right)
  rw [integral_neg,sub_self,neg_eq_zero] at h
  exact h
theorem standardPDF (x : ℝ) : gaussianPDFReal 0 1 x = (√(2*π))⁻¹ * w x := by
  unfold gaussianPDFReal w
  simp only [NNReal.coe_one, mul_one, sub_zero]
  congr 1
  congr 1
  ring
theorem integrable_poly_standard (p : ℝ[X]) :
    Integrable (fun x => p.eval x) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simpa only [toReal_gaussianPDF, standardPDF, smul_eq_mul, mul_assoc, mul_left_comm (w _) _ _,
    mul_comm (w _) _] using (integrable_poly_weight p).const_mul ((√(2*π))⁻¹)
theorem integrable_H_standard (n : ℕ) :
    Integrable (H n) (gaussianReal 0 1) := by
  change Integrable (fun x => H n x) (gaussianReal 0 1)
  simp_rw [H_eval_map]
  exact integrable_poly_standard _
theorem integrable_H_mul_standard (m n : ℕ) :
    Integrable (fun x => H m x * H n x) (gaussianReal 0 1) := by
  simp_rw [H_eval_map, ← eval_mul]
  exact integrable_poly_standard _
theorem integral_H_standard (n : ℕ) :
    (∫ x, H n x ∂gaussianReal 0 1) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [H]
  | succ n =>
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [standardPDF, smul_eq_mul, mul_assoc, mul_comm (w _) (H _ _)]
    rw [integral_const_mul, integral_H_succ_weight, mul_zero, ite_eq_right (Nat.succ_ne_zero n)]
theorem integral_H_mul_standard (m n : ℕ) :
    (∫ x, H m x * H n x ∂gaussianReal 0 1) = if m = n then (m.factorial : ℝ) else 0 := by
  classical
  change (∫ x, (hermite m).eval₂ (Int.castRingHom ℝ) x *
    (hermite n).eval₂ (Int.castRingHom ℝ) x ∂gaussianReal 0 1) = _
  simp_rw [HermiteWick.eval₂_hermite_mul_linearization]
  change (∫ x, ∑ k ∈ Finset.range (min m n+1), (k.factorial * m.choose k * n.choose k : ℕ) •
    H (m+n-2*k) x ∂gaussianReal 0 1) = _
  rw [integral_finsetSum]
  · simp_rw [nsmul_eq_mul, integral_const_mul, integral_H_standard]
    by_cases h : m = n
    · subst n
      rw [ite_eq_left rfl, Finset.sum_eq_single m]
      · simp [show m + m - 2 * m = 0 by omega]
      · intro k hk hkm
        have hk' := Finset.mem_range.mp hk
        simp [show m + m - 2 * k ≠ 0 by omega]
      · simp
    · rw [ite_eq_right h, Finset.sum_eq_zero]
      intro k hk
      have hk' := Finset.mem_range.mp hk
      simp [show m+n-2*k ≠ 0 by omega]
  · intro k hk
    simp only [nsmul_eq_mul]
    exact (integrable_H_standard _).const_mul _
#print axioms integral_H_mul_standard
#print axioms integrable_H_mul_standard
end Green17.HermiteGaussian
