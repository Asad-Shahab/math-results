module
public import Green17.BiasedNearPairTransfer

/-! The noisy-to-independent near-pair transfer with an arbitrary admissible
set on both endpoints, without loss from adding low-degree/dummy vertices. -/
public section
open scoped BigOperators
open MeasureTheory
namespace Green17
open Classical

theorem qualitative_biased_near_pair_transfer_on
    (p ℓ D ε : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (n : ℕ) (f : (Fin n → Bool) → E) (G : (Fin n → Bool) → Prop),
        ε ≤ finitePairEventMass (biasedWordPairMass p ℓ)
          (fun q => G q.1 ∧ G q.2 ∧ ‖f q.1-f q.2‖ ≤ D) →
        δ ≤ finitePairEventMass (independentWordPairMass p)
          (fun q => G q.1 ∧ G q.2 ∧ ‖f q.1-f q.2‖ ≤ R) := by
  let r := ε / 16
  have hr : 0 < r := div_pos hε (by norm_num)
  obtain ⟨C,hC,hsmall⟩ := exists_biasedBit_bucket_bound p ℓ r hp hp1 hℓ hℓ1 hr
  obtain ⟨R,hR,δ,hδ,H⟩ := GaussianHash.near_pairs_of_noisy_pairs_of_bucket_bound D C ε hC.le hε
  refine ⟨R,hR,δ,hδ,?_⟩
  intro E _ _ _ _ _ n f G hnear
  let X := Fin n → Bool
  let μ (x : X) := if G x then bernoulliWordMass p x else 0
  let ν (z : X × X) := if G z.1 ∧ G z.2 then biasedWordPairMass p ℓ z else 0
  have hμ (x : X) : 0 ≤ μ x := by
    dsimp only [μ]
    split <;> simp [bernoulliWordMass_nonneg p hp.le hp1.le]
  have hμ1 : ∑ x, μ x ≤ 1 := by
    rw [← bernoulliWordMass_total (I := Fin n) p]
    apply Finset.sum_le_sum
    intro x _
    dsimp only [μ]
    split <;> simp [bernoulliWordMass_nonneg p hp.le hp1.le]
  have hν (z : X × X) : 0 ≤ ν z := by
    dsimp only [ν]
    split <;> simp [biasedWordPairMass_nonneg p ℓ hp.le hp1.le hℓ hℓ1.le]
  have hlocal (A : Finset X) :
      finitePairEventMass ν (fun q => q.1 ∈ A ∧ q.2 ∈ A) ≤
        C * finiteSubsetMass μ A * √(finiteSubsetMass μ A) + r * finiteSubsetMass μ A := by
    have hh := hsmall n (fun x => x ∈ A ∧ G x)
    dsimp only at hh
    have hwd : ∀ x : X, tensorWordMass (bernoulliBitMass p) x = bernoulliWordMass p x :=
      fun _ => rfl
    simp only [hwd] at hh
    have hm : (∑ x, if x ∈ A ∧ G x then bernoulliWordMass p x else 0) =
        finiteSubsetMass μ A := by
      unfold finiteSubsetMass
      have hs := Finset.sum_subset (f := fun x : X =>
        if x ∈ A ∧ G x then bernoulliWordMass p x else 0) (Finset.subset_univ A)
        (fun x _ hx => by simp [hx])
      rw [← hs]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hg : G x <;> simp [μ, hx, hg]
    rw [hm] at hh
    convert hh using 1
    unfold finitePairEventMass
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
      by_cases hgx : G x <;> by_cases hgy : G y <;> simp [hx,hy,hgx,hgy,ν,biasedWordPairMass]
  have hne : ε ≤ finitePairEventMass ν (fun q => ‖f q.1 - f q.2‖ ≤ D) := by
    apply hnear.trans_eq
    apply Finset.sum_congr rfl
    intro z _
    by_cases hg : G z.1 ∧ G z.2 <;> by_cases hd : ‖f z.1 - f z.2‖ ≤ D <;>
      simp [ν,hg,hd]
  apply (H f μ ν r hμ hμ1 hν hr.le le_rfl hlocal hne).trans_eq
  apply Finset.sum_congr rfl
  intro z _
  by_cases hgx : G z.1 <;> by_cases hgy : G z.2 <;>
    by_cases hd : ‖f z.1-f z.2‖ ≤ R <;> simp [μ,hgx,hgy,hd,independentWordPairMass]

#print axioms qualitative_biased_near_pair_transfer_on
end Green17
