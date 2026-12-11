module
public import Green17.OrthogonalSwap

/-! Finite expansions in weighted orthonormal families. -/
public section
open scoped BigOperators
namespace Green17

/-- The weighted inner product of finite linear combinations. -/
theorem finiteWeightedInner_sum_mul {A J K : Type*} [Fintype A] [Fintype J] [Fintype K]
    (w : A → ℝ) (f : J → A → ℂ) (g : K → A → ℂ) (c : J → ℂ) (d : K → ℂ) :
    finiteWeightedInner w (fun a => ∑ j, c j * f j a) (fun a => ∑ k, d k * g k a) =
      ∑ j, ∑ k, c j * star (d k) * finiteWeightedInner w (f j) (g k) := by
  let H (a : A) (j : J) (k : K) :=
    (w a : ℂ) * ((c j * f j a) * star (d k * g k a))
  calc
    _ = ∑ a, ∑ j, ∑ k, H a j k := by
      unfold finiteWeightedInner
      apply Finset.sum_congr rfl
      intro a _
      rw [star_sum, Finset.sum_mul_sum]
      simp only [Finset.mul_sum, H]
    _ = ∑ j, ∑ a, ∑ k, H a j k := Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ a, H a j k :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      unfold finiteWeightedInner
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp only [H, star_mul]
      ring

/-- Squared norm of a finite orthonormal expansion. -/
theorem weighted_orthonormal_sum_norm_sq {A J : Type*} [Fintype A] [Fintype J] [DecidableEq J]
    (w : A → ℝ) (f : J → A → ℂ) (c : J → ℂ)
    (hf : ∀ j k, finiteWeightedInner w (f j) (f k) = if j = k then 1 else 0) :
    (∑ a, w a * ‖∑ j, c j * f j a‖ ^ 2) = ∑ j, ‖c j‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← finiteWeightedInner_self, finiteWeightedInner_sum_mul]
  simp_rw [hf]
  simp only [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · simp only [ite_true, mul_one, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
    ring
  · intro k _ h
    simp [Ne.symm h]
  · simp

/-- An orthonormal family stays orthonormal after taking products in two
independent copies of the same weighted space. -/
theorem weighted_orthonormal_pair {A J : Type*} [Fintype A] [Fintype J] [DecidableEq J]
    (w : A → ℝ) (f : J → A → ℂ)
    (hf : ∀ j k, finiteWeightedInner w (f j) (f k) = if j = k then 1 else 0)
    (j k : J × J) :
    finiteWeightedInner (fun p : A × A => w p.1 * w p.2)
      (fun p => f j.1 p.1 * f j.2 p.2) (fun p => f k.1 p.1 * f k.2 p.2) =
        if j = k then 1 else 0 := by
  rw [finiteWeightedInner_prod, hf, hf]
  by_cases h₁ : j.1 = k.1 <;> by_cases h₂ : j.2 = k.2 <;>
    simp [h₁,h₂,Prod.ext_iff]

end Green17
