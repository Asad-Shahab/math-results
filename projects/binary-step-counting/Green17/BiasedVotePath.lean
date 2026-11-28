module
public import Green17.BiasedNearPairTransfer

/-! Exact detailed balance rewrites the sampling trees used in the direct
product test as stationary two- and three-edge Markov paths. -/
public section
open scoped BigOperators
namespace Green17

theorem biasedBit_detailed_balance (p ℓ : ℝ) (x y : Bool) :
    bernoulliBitMass p x * bitNoiseKernel p ℓ x y =
      bernoulliBitMass p y * bitNoiseKernel p ℓ y x := by
  cases x <;> cases y <;> simp [bernoulliBitMass,bitNoiseKernel] <;> ring

theorem biasedWord_detailed_balance (p ℓ : ℝ) {n : ℕ} (x y : Fin n → Bool) :
    bernoulliWordMass p x * tensorWordNoise (bitNoiseKernel p ℓ) x y =
      bernoulliWordMass p y * tensorWordNoise (bitNoiseKernel p ℓ) y x := by
  simp only [bernoulliWordMass,tensorWordNoise,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => biasedBit_detailed_balance p ℓ _ _)

theorem biasedBit_kernel_pos (p ℓ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (x y : Bool) : 0 < bitNoiseKernel p ℓ x y := by
  apply add_pos_of_nonneg_of_pos
  · split <;> simp [hℓ]
  · apply mul_pos (sub_pos.mpr hℓ1)
    cases y <;> simp [bernoulliBitMass,hp,hp1]

theorem biasedBit_kernel_total (p ℓ : ℝ) (x : Bool) :
    (∑ y, bitNoiseKernel p ℓ x y) = 1 := by
  cases x <;> simp [bitNoiseKernel,bernoulliBitMass] <;> ring

theorem biasedWord_kernel_total (p ℓ : ℝ) {n : ℕ} (x : Fin n → Bool) :
    (∑ y, tensorWordNoise (bitNoiseKernel p ℓ) x y) = 1 := by
  rw [show (∑ y, tensorWordNoise (bitNoiseKernel p ℓ) x y) =
    ∑ y : Fin n → Bool, ∏ i, bitNoiseKernel p ℓ (x i) (y i) from rfl]
  rw [← Fintype.prod_sum]
  simp only [biasedBit_kernel_total, Finset.prod_const_one]

theorem biasedWord_two_edges_reorient (p ℓ : ℝ) {n : ℕ} (a b c : Fin n → Bool) :
    bernoulliWordMass p a * tensorWordNoise (bitNoiseKernel p ℓ) a b *
        tensorWordNoise (bitNoiseKernel p ℓ) a c =
      bernoulliWordMass p b * tensorWordNoise (bitNoiseKernel p ℓ) b a *
        tensorWordNoise (bitNoiseKernel p ℓ) a c := by rw [biasedWord_detailed_balance p ℓ a b]

theorem biasedWord_three_edges_reorient (p ℓ : ℝ) {n : ℕ} (a a' b b' : Fin n → Bool) :
    bernoulliWordMass p a * tensorWordNoise (bitNoiseKernel p ℓ) a a' *
        tensorWordNoise (bitNoiseKernel p ℓ) a b *
        tensorWordNoise (bitNoiseKernel p ℓ) a' b' =
      bernoulliWordMass p b * tensorWordNoise (bitNoiseKernel p ℓ) b a *
        tensorWordNoise (bitNoiseKernel p ℓ) a a' *
        tensorWordNoise (bitNoiseKernel p ℓ) a' b' := by
  rw [mul_assoc (bernoulliWordMass p a), mul_comm (tensorWordNoise (bitNoiseKernel p ℓ) a a'),
    ← mul_assoc, biasedWord_detailed_balance p ℓ a b]

#print axioms biasedWord_two_edges_reorient
#print axioms biasedWord_three_edges_reorient

end Green17
