module
public import Green17.OneSiteHypercontractive
public import Green17.BernoulliMismatch

/-! Every fixed biased-bit marginal has a positive 2-to-4 resampling
noise parameter. -/
public section
open scoped BigOperators
namespace Green17

@[expose] noncomputable def bitNoiseKernel (p θ : ℝ) (x y : Bool) : ℝ :=
  (if x=y then θ else 0)+(1-θ)*bernoulliBitMass p y

theorem exists_biasedBit_quartic_noise (p : ℝ) (hp : 0 < p) (hp₁ : p < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ f : Bool → ℝ,
      (∑ x, bernoulliBitMass p x * (∑ y, bitNoiseKernel p θ x y*f y)^4) ≤
        (∑ y, bernoulliBitMass p y*(f y)^2)^2 := by
  let σ := √(p*(1-p))
  let φ (x : Bool) := (realBit x-p)/σ
  have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hp (sub_pos.mpr hp₁))
  have hσ2 : σ^2 = p*(1-p) := Real.sq_sqrt (mul_nonneg hp.le (sub_nonneg.mpr hp₁.le))
  have hw : ∑ a, bernoulliBitMass p a = 1 := by simp [bernoulliBitMass]
  have hm : ∑ a, bernoulliBitMass p a*φ a = 0 := by
    simp [φ,bernoulliBitMass,realBit]
    field_simp [hσ.ne']
    ring
  have hv : ∑ a, bernoulliBitMass p a*(φ a)^2 = 1 := by
    simp only [Fintype.sum_bool,φ,bernoulliBitMass,realBit,ite_true, Bool.false_eq_true,ite_false,zero_sub]
    rw [div_pow,div_pow,hσ2]
    field_simp [hp.ne',sub_ne_zero.mpr (ne_of_gt hp₁)]
    ring
  obtain ⟨θ,hθ,hθ1,H⟩ := exists_oneSite_centered_noise (bernoulliBitMass p) φ hw hm hv
  refine ⟨θ,hθ,hθ1,?_⟩
  intro f
  let a := p*f true+(1-p)*f false
  let b := σ*(f true-f false)
  have ho (x : Bool) : (∑ y, bitNoiseKernel p θ x y*f y) = a+θ*b*φ x := by
    cases x <;> simp [bitNoiseKernel,bernoulliBitMass,realBit,φ,a,b]
      <;> field_simp [hσ.ne'] <;> ring
  have he : (∑ y, bernoulliBitMass p y*(f y)^2) = a^2+b^2 := by
    simp [bernoulliBitMass,a,b,mul_pow,hσ2]
    ring
  simp only [ho,he]
  exact H a b

end Green17
#print axioms Green17.exists_biasedBit_quartic_noise
