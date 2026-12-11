module
public import Green17.BoxNorm

/-! Cauchy–Schwarz across a finite family of coordinate splits. -/
public section
open scoped BigOperators
namespace Green17

/-- A pointwise geometric-mean bound persists under finite nonnegative averaging. -/
theorem sum_sq_le_sum_mul_sum_of_pointwise {J : Type*} (s : Finset J)
    (w a b c : J → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j) (ha : ∀ j ∈ s, 0 ≤ a j)
    (hb : ∀ j ∈ s, 0 ≤ b j) (hc : ∀ j ∈ s, 0 ≤ c j)
    (h : ∀ j ∈ s, a j ^ 2 ≤ b j * c j) :
    (∑ j ∈ s, w j * a j) ^ 2 ≤
      (∑ j ∈ s, w j * b j) * (∑ j ∈ s, w j * c j) := by
  let B := fun j => √(w j * b j)
  let C := fun j => √(w j * c j)
  have hB (j) (hj : j ∈ s) : B j ^ 2 = w j * b j := Real.sq_sqrt (mul_nonneg (hw j hj) (hb j hj))
  have hC (j) (hj : j ∈ s) : C j ^ 2 = w j * c j := Real.sq_sqrt (mul_nonneg (hw j hj) (hc j hj))
  have hloc : ∀ j ∈ s, w j * a j ≤ B j * C j := by
    intro j hj
    have hp : (w j * a j) ^ 2 ≤ (B j * C j) ^ 2 := by
      rw [mul_pow, mul_pow, hB j hj, hC j hj]
      calc
        _ ≤ w j ^ 2 * (b j * c j) := mul_le_mul_of_nonneg_left (h j hj) (sq_nonneg _)
        _ = _ := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hp
  have hn : 0 ≤ ∑ j ∈ s, w j * a j :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hw j hj) (ha j hj)
  calc
    _ ≤ (∑ j ∈ s, B j * C j) ^ 2 := pow_le_pow_left₀ hn (Finset.sum_le_sum hloc) 2
    _ ≤ (∑ j ∈ s, B j ^ 2) * (∑ j ∈ s, C j ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq s B C
    _ = _ := by
      rw [Finset.sum_congr rfl hB, Finset.sum_congr rfl hC]

/-- Mixed rectangular energies remain bounded by pure energies after
averaging over any finite family with nonnegative weights. -/
theorem rectEnergy_average_mixed_sq_le {J X Y : Type*} [Fintype X] [Fintype Y]
    (s : Finset J) (w : J → ℝ) (u : J → X → ℝ) (v : J → Y → ℝ)
    (f g : J → X → Y → ℂ)
    (hw : ∀ j ∈ s, 0 ≤ w j) (hu : ∀ j x, 0 ≤ u j x) (hv : ∀ j y, 0 ≤ v j y) :
    (∑ j ∈ s, w j * rectEnergy (u j) (v j) (f j) (g j)) ^ 2 ≤
      (∑ j ∈ s, w j * rectEnergy (u j) (v j) (f j) (f j)) *
      (∑ j ∈ s, w j * rectEnergy (u j) (v j) (g j) (g j)) :=
  sum_sq_le_sum_mul_sum_of_pointwise s w _ _ _ hw
    (fun j _ => rectEnergy_nonneg _ _ _ _ (hu j))
    (fun j _ => rectEnergy_nonneg _ _ _ _ (hu j))
    (fun j _ => rectEnergy_nonneg _ _ _ _ (hu j))
    (fun j _ => rectEnergy_mixed_sq_le _ _ _ _ (hu j) (hv j))

end Green17
