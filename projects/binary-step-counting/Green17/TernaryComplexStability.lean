module
public import Green17.TernaryNoiseModes
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Complex ternary noise stability and its low-degree spectral mass. -/
public section
open scoped BigOperators
namespace Green17
open Classical

@[expose] noncomputable def ternaryComplexStability (θ : ℝ) {n : ℕ}
    (f : (Fin n → Fin 3) → ℂ) : ℝ :=
  ∑ x, ∑ y, tensorWordMass ternaryNoiseWeight x *
    tensorWordNoise (ternaryNoiseKernel θ) x y * (f x * star (f y)).re

@[expose] noncomputable def ternaryComplexCoefficientEnergy {n : ℕ}
    (f : (Fin n → Fin 3) → ℂ) (k : Fin n → Fin 3) : ℝ :=
  (ternaryWordCoeff (fun x => (f x).re) k)^2 + (ternaryWordCoeff (fun x => (f x).im) k)^2

theorem ternaryComplexStability_factor (θ : ℝ) {n : ℕ} (f : (Fin n → Fin 3) → ℂ) :
    ternaryComplexStability θ f =
      ∑ k, θ ^ ternaryWordDegree k * ternaryComplexCoefficientEnergy f k := by
  let fr := fun x => (f x).re
  let fi := fun x => (f x).im
  let μ := tensorWordMass (n := n) ternaryNoiseWeight
  let K := tensorWordNoise (n := n) (ternaryNoiseKernel θ)
  have h := (ternaryWordNoise_bilinear θ fr fr)
  have hi := (ternaryWordNoise_bilinear θ fi fi)
  calc
    _ = (∑ x, μ x * fr x * ∑ y, K x y * fr y) +
        (∑ x, μ x * fi x * ∑ y, K x y * fi y) := by
      unfold ternaryComplexStability
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      dsimp [fr,fi,μ,K]
      rw [Complex.mul_re,Complex.conj_re,Complex.conj_im]
      ring
    _ = _ := by
      rw [h,hi,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      unfold ternaryComplexCoefficientEnergy
      change _ = θ^ternaryWordDegree k*((ternaryWordCoeff fr k)^2+(ternaryWordCoeff fi k)^2)
      ring

theorem ternaryComplexEnergy_parseval {n : ℕ} (f : (Fin n → Fin 3) → ℂ) :
    ∑ k, ternaryComplexCoefficientEnergy f k =
      ∑ x, tensorWordMass ternaryNoiseWeight x * ‖f x‖^2 := by
  unfold ternaryComplexCoefficientEnergy
  rw [Finset.sum_add_distrib, ← ternaryWordCoeff_parseval, ← ternaryWordCoeff_parseval,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_add,Complex.sq_norm,Complex.normSq_apply]
  ring

/-- Positive stability for bounded functions gives uniformly positive energy
in degrees at most a dimension-independent cutoff. -/
theorem ternaryComplexStability_low_degree (θ δ : ℝ)
    (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hδ : 0 < δ) :
    ∃ D : ℕ, ∀ {n : ℕ} (f : (Fin n → Fin 3) → ℂ),
      (∀ x, ‖f x‖ ≤ 1) → δ ≤ ternaryComplexStability θ f →
      δ/2 ≤ ∑ k ∈ Finset.univ.filter (fun k => ternaryWordDegree k ≤ D),
        ternaryComplexCoefficientEnergy f k := by
  obtain ⟨D,hD⟩ : ∃ D : ℕ, θ^D < δ/2 := exists_pow_lt_of_lt_one (by positivity) hθ1
  refine ⟨D,?_⟩
  intro n f hf hstab
  have energy : ∑ k, ternaryComplexCoefficientEnergy f k ≤ 1 := by
    rw [ternaryComplexEnergy_parseval]
    have hμ1 : ∑ x : Fin n → Fin 3, tensorWordMass ternaryNoiseWeight x = 1 := by
      unfold tensorWordMass
      rw [← Fintype.prod_sum]
      have e : ∑ s : Fin 3, ternaryNoiseWeight s = 1 := by norm_num [ternaryNoiseWeight]
      simp [e]
    rw [← hμ1]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right
      (Finset.prod_nonneg (fun i _ => by norm_num [ternaryNoiseWeight]))
      (pow_le_one₀ (norm_nonneg _) (hf x))
  have hs : ternaryComplexStability θ f ≤
      (∑ k ∈ Finset.univ.filter (fun k => ternaryWordDegree k ≤ D), ternaryComplexCoefficientEnergy f k) +
        (δ/2)*(∑ k, ternaryComplexCoefficientEnergy f k) := by
    rw [ternaryComplexStability_factor,Finset.sum_filter,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    have h₀ : 0 ≤ ternaryComplexCoefficientEnergy f k := add_nonneg (sq_nonneg _) (sq_nonneg _)
    by_cases hk : ternaryWordDegree k ≤ D
    · simp only [hk,ite_true]
      exact (mul_le_of_le_one_left h₀ (pow_le_one₀ hθ hθ1.le)).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) h₀))
    · simp only [hk,ite_false,zero_add]
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_of_le_one hθ hθ1.le (by omega : D ≤ ternaryWordDegree k)).trans hD.le) h₀
  have ht := mul_le_of_le_one_right (show 0 ≤ δ/2 by positivity) energy
  linarith

#print axioms ternaryComplexStability_low_degree
end Green17
