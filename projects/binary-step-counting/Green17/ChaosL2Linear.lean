module
public import Green17.TensorSymmetrization
public import Green17.ChaosMultiplicationBound

public section
open MeasureTheory
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

theorem chaosL2_coefficients_ae (A : (Fin d → ι) → ℝ) :
    (chaosL2 A : (ι → ℝ) → ℝ) =ᵐ[std ι] chaos A :=
  (memLp_chaos A).coeFn_toLp

theorem chaosL2_zero_array : chaosL2 (0 : (Fin d → ι) → ℝ) = 0 := by
  apply Lp.ext
  filter_upwards [chaosL2_coefficients_ae (0 : (Fin d → ι) → ℝ), Lp.coeFn_zero ℝ 2 (std ι)] with x hx h0
  rw [hx, h0]
  simp [chaos]

theorem chaosL2_add_arrays (A B : (Fin d → ι) → ℝ) :
    chaosL2 (A+B) = chaosL2 A + chaosL2 B := by
  apply Lp.ext
  filter_upwards [chaosL2_coefficients_ae (A+B), chaosL2_coefficients_ae A,
    chaosL2_coefficients_ae B, Lp.coeFn_add (chaosL2 A) (chaosL2 B)] with x h₀ h₁ h₂ h₃
  rw [h₀, h₃, Pi.add_apply, h₁, h₂]
  simp only [chaos, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem chaosL2_smul_array (a : ℝ) (A : (Fin d → ι) → ℝ) :
    chaosL2 (a • A) = a • chaosL2 A := by
  apply Lp.ext
  filter_upwards [chaosL2_coefficients_ae (a • A), chaosL2_coefficients_ae A,
    Lp.coeFn_smul a (chaosL2 A)] with x h₀ h₁ h₂
  rw [h₀, h₂, Pi.smul_apply, h₁]
  simp only [chaos, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem chaosL2_sum_arrays {T : Type*} (s : Finset T) (A : T → (Fin d → ι) → ℝ) :
    chaosL2 (∑ t ∈ s, A t) = ∑ t ∈ s, chaosL2 (A t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (chaosL2_zero_array (ι := ι) (d := d))
  | @insert t s ht ih => rw [Finset.sum_insert ht, Finset.sum_insert ht, chaosL2_add_arrays, ih]

theorem chaosL2_transport_array {e : ℕ} (h : d=e) (A : (Fin d → ι) → ℝ) :
    chaosL2 (transportArray h A) = chaosL2 A := by
  subst e
  rfl

#print axioms chaosL2_sum_arrays
end Green17.SymmetricChaos
