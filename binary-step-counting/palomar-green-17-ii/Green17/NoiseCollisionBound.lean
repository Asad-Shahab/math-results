module
public import Green17.FiniteClusterCover

/-! Dimension-independent collision estimate from a low and high degree
split of the bucket indicators. -/
public section
open scoped BigOperators
namespace Green17

theorem noisy_collision_le_independent {K : Type*} [Fintype K]
    (p P : K → ℝ) (C r : ℝ) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k ≤ 1)
    (hlocal : ∀ k, P k ≤ C*p k*√(p k)+r*p k) :
    ∑ k, P k ≤ C*√(√(∑ k, (p k)^2))+r := by
  let Q := ∑ k, (p k)^2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmax (k : K) : p k ≤ √Q := by
    apply (Real.le_sqrt (hp k) hQ).2
    exact Finset.single_le_sum (fun j _ => sq_nonneg (p j)) (Finset.mem_univ k)
  calc
    _ ≤ ∑ k, (C*p k*√(√Q)+r*p k) := by
      exact Finset.sum_le_sum fun k _ => (hlocal k).trans
        (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hmax k))
          (mul_nonneg hC (hp k))) le_rfl)
    _ = (C*√(√Q)+r)*(∑ k, p k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ _ := mul_le_of_le_one_right (add_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) hr) hs

end Green17
#print axioms Green17.noisy_collision_le_independent
