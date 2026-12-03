module
public import Green17.TernaryPhaseSupportLaw

public section
open scoped BigOperators
namespace Green17.GaussianCounting

/-- The chosen primitive third root in the covariance matrix of Eq. (18). -/
@[expose] noncomputable def omega : ℂ := -(1/2) + (Real.sqrt 3 / 2 : ℝ) * Complex.I

@[expose] noncomputable def cubicScore (s : Fin 3) : ℂ := omega ^ s.val

theorem omega_sq : omega ^ 2 = star omega := by
  have h : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [omega, pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
  · nlinarith
  · ring

theorem omega_sum_zero : 1 + omega + omega ^ 2 = 0 := by
  rw [omega_sq]
  apply Complex.ext <;> simp [omega,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem cubicScore_sum : ∑ x : Fin 3, cubicScore x = 0 := by
  simpa [Fin.sum_univ_three,cubicScore] using omega_sum_zero

#print axioms cubicScore_sum
end Green17.GaussianCounting
