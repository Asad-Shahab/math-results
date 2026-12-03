module
public import Green17.DirectProductMaskLaw

/-! Exact pair law of two independent fair children of the same Bernoulli parent. -/
public section
open scoped BigOperators
namespace Green17
namespace FairChildMaskLaw
open Classical

@[expose] noncomputable def childBias (r : ℝ) : ℝ := r/2

@[expose] noncomputable def childNoise (r : ℝ) : ℝ :=
  (1/2-childBias r)/(1-childBias r)

@[expose] noncomputable def childRow (parent child : Bool) : ℝ :=
  if parent then 1/2 else if child then 0 else 1

@[expose] noncomputable def localMass (r : ℝ) (parent a b : Bool) : ℝ :=
  bernoulliBitMass r parent * (childRow parent a * childRow parent b)

theorem childParameters (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    0 < childBias r ∧ childBias r < 1 ∧ 0 < childNoise r ∧ childNoise r < 1 := by
  have hp : 0 < childBias r := by unfold childBias; linarith
  have hp1 : childBias r < 1/2 := by unfold childBias; linarith
  have hd : 0 < 1-childBias r := by linarith
  refine ⟨hp,by linarith,div_pos (by linarith) hd,?_⟩
  apply (div_lt_one hd).mpr
  norm_num

theorem localMass_nonneg (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (parent a b : Bool) :
    0 ≤ localMass r parent a b := by
  cases parent <;> cases a <;> cases b <;>
    simp [localMass,childRow,bernoulliBitMass,hr,hr1]

theorem childRow_total (parent : Bool) : ∑ a : Bool, childRow parent a = 1 := by
  cases parent <;> norm_num [childRow]

theorem localMass_total (r : ℝ) : ∑ parent : Bool, ∑ a : Bool, ∑ b : Bool, localMass r parent a b = 1 := by
  simp only [localMass,← Finset.mul_sum,childRow_total,mul_one]
  simp [bernoulliBitMass]

theorem local_endpoint (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (a b : Bool) :
    (∑ parent : Bool, localMass r parent a b) =
      bernoulliBitMass (childBias r) a * bitNoiseKernel (childBias r) (childNoise r) a b := by
  have hden : 2-r ≠ 0 := ne_of_gt (by linarith)
  cases a <;> cases b <;>
    norm_num [localMass,childRow,bernoulliBitMass,bitNoiseKernel,childNoise,childBias] <;>
    field_simp [hden] <;> ring

/-- For each pair of fixed child words, summing over the common parent
gives the stationary biased pair law exactly. -/
theorem tensor_endpoint {I : Type*} [Fintype I] [DecidableEq I]
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (a b : I → Bool) :
    (∑ parent : I → Bool, ∏ i, localMass r (parent i) (a i) (b i)) =
      bernoulliWordMass (childBias r) a * ∏ i, bitNoiseKernel (childBias r) (childNoise r) (a i) (b i) := by
  rw [← Fintype.prod_sum (fun i parent => localMass r parent (a i) (b i))]
  simp only [local_endpoint r hr hr1, Finset.prod_mul_distrib,bernoulliWordMass]

/-- Expected-event pushforward to the exact noisy endpoint law. -/
theorem tensor_expectation {I : Type*} [Fintype I] [DecidableEq I]
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (F : (I → Bool) → (I → Bool) → ℝ) :
    (∑ parent : I → Bool, ∑ a : I → Bool, ∑ b : I → Bool,
      (∏ i, localMass r (parent i) (a i) (b i))* F a b) =
      ∑ a : I → Bool, ∑ b : I → Bool,
        (bernoulliWordMass (childBias r) a * ∏ i, bitNoiseKernel (childBias r) (childNoise r) (a i) (b i)) *
          F a b := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_mul,tensor_endpoint r hr hr1]

theorem tensor_total {I : Type*} [Fintype I] [DecidableEq I]
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    (∑ parent : I → Bool, ∑ a : I → Bool, ∑ b : I → Bool,
      ∏ i, localMass r (parent i) (a i) (b i)) = 1 := by
  have H := tensor_expectation r hr hr1 (fun (_ _ : I → Bool) => 1)
  simp only [mul_one] at H
  rw [H]
  have hrow (a : I → Bool) : (∑ b : I → Bool,
      ∏ i, bitNoiseKernel (childBias r) (childNoise r) (a i) (b i)) = 1 := by
    rw [← Fintype.prod_sum]
    simp only [bitNoiseKernel_total,Finset.prod_const_one]
  simp only [← Finset.mul_sum,hrow,mul_one]
  exact bernoulliWordMass_total _


/-- Before marginalizing, the two child choices are conditionally independent
given their common parent mask. -/
theorem tensor_conditional_factor {I : Type*} [Fintype I]
    (r : ℝ) (parent a b : I → Bool) :
    (∏ i, localMass r (parent i) (a i) (b i)) =
      bernoulliWordMass r parent * ((∏ i, childRow (parent i) (a i)) *
        ∏ i, childRow (parent i) (b i)) := by
  simp only [localMass,bernoulliWordMass,Finset.prod_mul_distrib]

theorem tensor_child_row_total {I : Type*} [Fintype I] [DecidableEq I] (parent : I → Bool) :
    (∑ a : I → Bool, ∏ i, childRow (parent i) (a i)) = 1 := by
  rw [← Fintype.prod_sum (fun i a => childRow (parent i) a)]
  simp only [childRow_total,Finset.prod_const_one]

theorem tensor_child_support {I : Type*} [Fintype I] [DecidableEq I]
    (r : ℝ) (parent a b : I → Bool) (i : I) (hp : parent i = false)
    (h : a i = true ∨ b i = true) :
    (∏ i, localMass r (parent i) (a i) (b i)) = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rcases h with h | h <;> simp [localMass,childRow,hp,h]

end FairChildMaskLaw
end Green17
