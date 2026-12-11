module
public import Green17.PhaseSpectralModes

/-! Finite weighted spectral L² errors imply the mean-distance hypothesis. -/
public section
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17 MeasureTheory

theorem weighted_mean_le_sqrt_second {X : Type*} [Fintype X] (w f : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1) :
    (∑ x, w x*f x) ≤ Real.sqrt (∑ x, w x*(f x)^2) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun x => w x*f x) (f := w) (g := fun x => w x*(f x)^2)
    (fun x _ => hw x) (fun x _ => mul_nonneg (hw x) (sq_nonneg _))
    (fun x _ => le_of_eq (by ring))
  rw [hw1,one_mul] at h
  exact Real.le_sqrt_of_sq_le h

theorem integral_feature_dist_le_l2 {X J : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype J] (μ : Measure X) [IsProbabilityMeasure μ]
    {n : ℕ} (f g : (Fin n → X) → (J → ℂ)) :
    (∫ x, dist (f x) (g x) ∂(Measure.pi fun _ : Fin n => μ)) ≤
      ∑ j : J, Real.sqrt (∑ x : Fin n → X,
        coordinateProductWeight (fun _ d => μ.real {d}) x * ‖f x j-g x j‖^2) := by
  rw [finitePi_integral_eq_weight_sum μ]
  let w (x : Fin n → X) := coordinateProductWeight (fun _ d => μ.real {d}) x
  have hw (x : Fin n → X) : 0 ≤ w x := Finset.prod_nonneg fun _ _ => measureReal_nonneg
  have hw1 : ∑ x, w x = 1 := finitePi_weight_total μ
  calc
    _ ≤ ∑ x : Fin n → X, w x * ∑ j, dist (f x j) (g x j) := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hw x)
      apply (dist_pi_le_iff (Finset.sum_nonneg fun _ _ => dist_nonneg)).mpr
      exact fun j => Finset.single_le_sum (fun _ _ => dist_nonneg) (Finset.mem_univ j)
    _ = ∑ j, ∑ x : Fin n → X, w x * dist (f x j) (g x j) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [dist_eq_norm] using weighted_mean_le_sqrt_second w
        (fun x => dist (f x j) (g x j)) hw hw1

#print axioms integral_feature_dist_le_l2
end Green17.PhaseHaar
