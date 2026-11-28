module
public import Green17.GaussianHashCluster
public import Green17.BiasedBitSmallSet

/-! The qualitative form of BKLM VI Theorem 11, with constants uniform
over both dimensions, sufficient for the qualitative direct-product test. -/
public section
open scoped BigOperators
open MeasureTheory
namespace Green17
open Classical

@[expose] noncomputable def biasedWordPairMass (p ℓ : ℝ) {n : ℕ}
    (q : (Fin n → Bool) × (Fin n → Bool)) : ℝ :=
  bernoulliWordMass p q.1 * tensorWordNoise (bitNoiseKernel p ℓ) q.1 q.2

@[expose] noncomputable def independentWordPairMass (p : ℝ) {n : ℕ}
    (q : (Fin n → Bool) × (Fin n → Bool)) : ℝ :=
  bernoulliWordMass p q.1 * bernoulliWordMass p q.2

theorem bernoulliWordMass_nonneg (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (x : Fin n → Bool) : 0 ≤ bernoulliWordMass p x := by
  apply Finset.prod_nonneg
  intro i _
  cases x i <;> simp [bernoulliBitMass,hp,hp1]

theorem biasedWordPairMass_nonneg (p ℓ : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) {n : ℕ} (q : (Fin n → Bool) × (Fin n → Bool)) :
    0 ≤ biasedWordPairMass p ℓ q := by
  apply mul_nonneg (bernoulliWordMass_nonneg p hp hp1 _)
  apply Finset.prod_nonneg
  intro i _
  unfold bitNoiseKernel
  apply add_nonneg
  · split <;> simp [hℓ]
  · apply mul_nonneg (sub_nonneg.mpr hℓ1)
    cases q.2 i <;> simp [bernoulliBitMass,hp,hp1]

/-- Positive probability of bounded distance for noisy pairs implies positive
probability of bounded distance for independent pairs, uniformly in both dimensions. -/
theorem qualitative_biased_near_pair_transfer
    (p ℓ D ε : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (n : ℕ) (f : (Fin n → Bool) → E),
        ε ≤ finitePairEventMass (biasedWordPairMass p ℓ) (fun q => ‖f q.1-f q.2‖ ≤ D) →
        δ ≤ finitePairEventMass (independentWordPairMass p) (fun q => ‖f q.1-f q.2‖ ≤ R) := by
  let r := ε / 16
  have hr : 0 < r := div_pos hε (by norm_num)
  obtain ⟨C,hC,hsmall⟩ := exists_biasedBit_bucket_bound p ℓ r hp hp1 hℓ hℓ1 hr
  obtain ⟨R,hR,δ,hδ,H⟩ := GaussianHash.near_pairs_of_noisy_pairs_of_bucket_bound D C ε hC.le hε
  refine ⟨R,hR,δ,hδ,?_⟩
  intro E _ _ _ _ _ n f hnear
  refine H f (bernoulliWordMass p) (biasedWordPairMass p ℓ) r
    (bernoulliWordMass_nonneg p hp.le hp1.le) (bernoulliWordMass_total p).le
    (biasedWordPairMass_nonneg p ℓ hp.le hp1.le hℓ hℓ1.le) hr.le le_rfl ?_ hnear
  intro A
  have H' := hsmall n (fun x => x ∈ A)
  dsimp only at H'
  have hwd : ∀ x : Fin n → Bool, tensorWordMass (bernoulliBitMass p) x = bernoulliWordMass p x :=
    fun _ => rfl
  simp only [hwd] at H'
  have hm : (∑ x, if x ∈ A then bernoulliWordMass p x else 0) =
      finiteSubsetMass (bernoulliWordMass p) A := by
    rw [← Finset.sum_filter]
    unfold finiteSubsetMass
    congr 1
    ext x
    simp
  rw [hm] at H'
  convert H' using 1
  unfold finitePairEventMass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hh : x ∈ A ∧ y ∈ A <;> simp [hh,biasedWordPairMass]

#print axioms qualitative_biased_near_pair_transfer

end Green17
