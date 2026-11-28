module
public import Green17.PhaseShortList

/-! Exact finite refinement energy for the characteristic-factor argument. -/
public section
open scoped BigOperators
namespace Green17
namespace FiniteFactorEnergy
open Classical
variable {X Y Z : Type*} [Fintype X]

@[expose] noncomputable def cellMass (w : X → ℝ) (a : X → Y) (y : Y) : ℝ :=
  ∑ x, if a x = y then w x else 0

@[expose] noncomputable def cellMean (w f : X → ℝ) (a : X → Y) (y : Y) : ℝ :=
  (∑ x, if a x = y then w x * f x else 0) / cellMass w a y

theorem cellMean_nonneg (w f : X → ℝ) (a : X → Y) (y : Y)
    (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 0 ≤ f x) : 0 ≤ cellMean w f a y := by
  apply div_nonneg
  · exact Finset.sum_nonneg fun x _ => by split <;> simp [mul_nonneg (hw x) (hf x)]
  · exact Finset.sum_nonneg fun x _ => by split <;> simp [hw]

theorem cellMean_le_one (w f : X → ℝ) (a : X → Y) (y : Y)
    (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, f x ≤ 1) : cellMean w f a y ≤ 1 := by
  let m := cellMass w a y
  have hm : 0 ≤ m := Finset.sum_nonneg fun x _ => by split <;> simp [hw]
  by_cases h : m = 0
  · simp [cellMean,show cellMass w a y = 0 from h]
  · apply (div_le_iff₀ (lt_of_le_of_ne hm (Ne.symm h))).2
    rw [one_mul]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : a x = y
    · simp only [hx,ite_true]
      exact mul_le_of_le_one_right (hw x) (hf x)
    · simp [hx]

theorem cellMean_balance (w f : X → ℝ) (a : X → Y) (y : Y)
    (hw : ∀ x, 0 ≤ w x) :
    (∑ x, if a x = y then w x * (f x - cellMean w f a y) else 0) = 0 := by
  let m := cellMass w a y
  let W (x : X) := if a x = y then w x else 0
  have hw' (x : X) : 0 ≤ W x := by by_cases h : a x = y <;> simp [W,h,hw]
  have hsum : ∑ x, W x = m := rfl
  have hs : (∑ x, if a x = y then w x * (f x-cellMean w f a y) else 0) =
      (∑ x, W x*f x) - m * cellMean w f a y := by
    rw [← hsum,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : a x = y <;> simp [W,hx,mul_sub]
  rw [hs]
  by_cases hm : m = 0
  · have hz (x : X) : W x = 0 := by
      have h := Finset.single_le_sum (fun x _ => hw' x) (Finset.mem_univ x)
      rw [hsum,hm] at h
      exact le_antisymm h (hw' x)
    simp [hz,hm]
  · have he : m * cellMean w f a y = ∑ x, W x*f x := by
      unfold cellMean
      change m * ((_ : ℝ) / m) = _
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ hm]
      exact Finset.sum_congr rfl fun x _ => by by_cases hx : a x = y <;> simp [W,hx]
    rw [he,sub_self]

theorem residual_orthogonal [Fintype Y] (w f : X → ℝ) (a : X → Y) (g : Y → ℝ)
    (hw : ∀ x, 0 ≤ w x) :
    (∑ x, w x * (f x - cellMean w f a (a x)) * g (a x)) = 0 := by
  calc
    _ = ∑ x, ∑ y : Y, if a x = y then w x * (f x-cellMean w f a y)*g y else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      simp [Finset.sum_ite_eq]
    _ = ∑ y : Y, (∑ x, if a x = y then w x * (f x-cellMean w f a y) else 0)*g y := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : a x = y <;> simp [hx]
    _ = 0 := by simp [cellMean_balance w f a _ hw]

/-- Advancing a partition which detects a residual correlation gives an exact
quadratic gain, independent of the number of cells. -/
theorem refine_energy [Fintype Y] [Fintype Z] (w f : X → ℝ) (a : X → Y) (b : X → Z)
    (forget : Z → Y) (hsub : ∀ x, forget (b x) = a x) (hw : ∀ x, 0 ≤ w x) :
    (∑ x, w x * (cellMean w f b (b x))^2) =
      (∑ x, w x * (cellMean w f a (a x))^2) +
      ∑ x, w x * (cellMean w f b (b x)-cellMean w f a (a x))^2 := by
  let g (x : X) := cellMean w f a (a x)
  let h (x : X) := cellMean w f b (b x)
  have H₁ := residual_orthogonal w f a (cellMean w f a) hw
  have H₂ := residual_orthogonal w f b (fun z => cellMean w f a (forget z)) hw
  simp only [hsub] at H₂
  have he : (∑ x, w x * (h x-g x)*g x) = 0 := by
    calc
      _ = (∑ x, w x * (f x-g x)*g x)-(∑ x, w x * (f x-h x)*g x) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      _ = 0 := by rw [H₁,H₂,sub_self]
  calc
    _ = (∑ x, w x *(g x)^2) + (∑ x, w x *(h x-g x)^2) +
        2*(∑ x, w x *(h x-g x)*g x) := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by dsimp [h,g]; ring
    _ = _ := by rw [he,mul_zero,add_zero]

#print axioms refine_energy
end FiniteFactorEnergy
end Green17
