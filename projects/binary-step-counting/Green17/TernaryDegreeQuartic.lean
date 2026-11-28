module
public import Green17.TernaryNoiseModes
public import Green17.FiniteAlphabetNoise

public section
open scoped BigOperators
namespace Green17

/-- Squared energy of a ternary product polynomial in its orthonormal modes. -/
theorem ternaryModeSum_energy {n : ℕ} (c : (Fin n → Fin 3) → ℝ) :
    (∑ x, tensorWordMass ternaryNoiseWeight x * (∑ k, c k * ternaryWordScore k x)^2) =
      ∑ k, (c k)^2 := by
  classical
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  calc
    _ = ∑ l, (c k * c l) * ∑ x, tensorWordMass ternaryNoiseWeight x *
      (ternaryWordScore k x * ternaryWordScore l x) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = c k * c k := by
      simp only [ternaryWordScore_orthogonal, mul_ite, mul_one, mul_zero]
      simp

/-- Product resampling acts diagonally on an arbitrary finite mode expansion. -/
theorem ternaryModeSum_noise {n : ℕ} (θ : ℝ) (c : (Fin n → Fin 3) → ℝ)
    (x : Fin n → Fin 3) :
    (∑ y, tensorWordNoise (ternaryNoiseKernel θ) x y *
      (∑ k, c k * ternaryWordScore k y)) =
      ∑ k, (θ ^ ternaryWordDegree k * c k) * ternaryWordScore k x := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = c k * ∑ y, tensorWordNoise (ternaryNoiseKernel θ) x y * ternaryWordScore k y := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [ternaryWordScore_noise]; ring

/-- Dimension-free quartic estimate for degree-bounded ternary mode expansions. -/
theorem exists_ternaryDegreeQuartic :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ {n : ℕ} (d : ℕ)
      (c : (Fin n → Fin 3) → ℝ) (_ : ∀ k, d < ternaryWordDegree k → c k = 0),
      (∑ x, tensorWordMass ternaryNoiseWeight x * (∑ k, c k * ternaryWordScore k x)^4)
        ≤ ((θ⁻¹)^(2*d) * ∑ k, (c k)^2)^2 := by
  have hp (i : Fin 3) : 0 < ternaryNoiseWeight i := by norm_num [ternaryNoiseWeight]
  have hm : ∑ i : Fin 3, ternaryNoiseWeight i = 1 := by
    norm_num [Fin.sum_univ_three, ternaryNoiseWeight]
  obtain ⟨θ, ht, ht1, hkernel⟩ :=
    FiniteAlphabetNoise.exists_uniform_kernel_quartic ternaryNoiseWeight hp hm
  refine ⟨θ, ht, ht1, ?_⟩
  intro n d c hc
  have hk : ∀ f : Fin 3 → ℝ,
      (∑ a, ternaryNoiseWeight a * (∑ b, ternaryNoiseKernel θ a b * f b)^4)
        ≤ (∑ b, ternaryNoiseWeight b * f b^2)^2 := hkernel
  let b : (Fin n → Fin 3) → ℝ := fun k => (θ⁻¹)^ternaryWordDegree k * c k
  have h := tensorWordNoise_quartic ternaryNoiseWeight (ternaryNoiseKernel θ)
    (fun i => (hp i).le) hk n (fun x => ∑ k, b k * ternaryWordScore k x)
  have hcancel (k : Fin n → Fin 3) : θ ^ ternaryWordDegree k * b k = c k := by
    dsimp [b]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht.ne', one_pow, one_mul]
  simp_rw [ternaryModeSum_noise, hcancel, ternaryModeSum_energy] at h
  refine h.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => sq_nonneg (b k)) ?_ 2)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  by_cases hd : ternaryWordDegree k ≤ d
  · dsimp [b]
    rw [mul_pow, ← pow_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg (c k))
    exact pow_le_pow_right₀ ((one_le_inv₀ ht).2 ht1.le) (by omega)
  · simp [b, hc k (lt_of_not_ge hd)]

#print axioms exists_ternaryDegreeQuartic
end Green17
