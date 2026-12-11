module
public import Green17.GaussianHashCluster
public import Green17.TernaryNoiseSmallSet
public import Green17.FiniteAlphabetNoise

/-! The ternary noisy-to-independent near-pair transfer preserves an arbitrary
admissible set on both endpoints. -/
public section
open scoped BigOperators
open MeasureTheory
namespace Green17
open Classical

@[expose] noncomputable def ternaryWordPairMass (ℓ : ℝ) {n : ℕ}
    (q : (Fin n → Fin 3) × (Fin n → Fin 3)) : ℝ :=
  tensorWordMass ternaryNoiseWeight q.1 * tensorWordNoise (ternaryNoiseKernel ℓ) q.1 q.2

@[expose] noncomputable def independentTernaryWordPairMass {n : ℕ}
    (q : (Fin n → Fin 3) × (Fin n → Fin 3)) : ℝ :=
  tensorWordMass ternaryNoiseWeight q.1 * tensorWordMass ternaryNoiseWeight q.2

theorem ternaryWordMass_nonneg {n : ℕ} (x : Fin n → Fin 3) :
    0 ≤ tensorWordMass ternaryNoiseWeight x :=
  Finset.prod_nonneg fun _ _ => by norm_num [ternaryNoiseWeight]

theorem ternaryWordMass_total (n : ℕ) :
    (∑ x : Fin n → Fin 3, tensorWordMass ternaryNoiseWeight x) = 1 := by
  unfold tensorWordMass
  rw [← Fintype.prod_sum (fun (_ : Fin n) x => ternaryNoiseWeight x)]
  have h : (∑ x : Fin 3, ternaryNoiseWeight x) = 1 := by norm_num [ternaryNoiseWeight]
  simp only [h, Finset.prod_const_one]

theorem ternaryWordPairMass_nonneg (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) {n : ℕ}
    (q : (Fin n → Fin 3) × (Fin n → Fin 3)) : 0 ≤ ternaryWordPairMass ℓ q := by
  apply mul_nonneg (ternaryWordMass_nonneg _)
  apply Finset.prod_nonneg
  intro i _
  unfold ternaryNoiseKernel
  apply add_nonneg
  · split <;> first | exact hℓ | exact le_rfl
  · exact mul_nonneg (sub_nonneg.mpr hℓ1) (by norm_num [ternaryNoiseWeight])

theorem qualitative_ternary_near_pair_transfer_on
    (ℓ D ε : ℝ)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (n : ℕ) (f : (Fin n → Fin 3) → E) (G : (Fin n → Fin 3) → Prop),
        ε ≤ finitePairEventMass (ternaryWordPairMass ℓ)
          (fun q => G q.1 ∧ G q.2 ∧ ‖f q.1-f q.2‖ ≤ D) →
        δ ≤ finitePairEventMass (independentTernaryWordPairMass)
          (fun q => G q.1 ∧ G q.2 ∧ ‖f q.1-f q.2‖ ≤ R) := by
  let r := ε / 16
  have hr : 0 < r := div_pos hε (by norm_num)
  obtain ⟨θ,hθ,hθ1,hq⟩ := FiniteAlphabetNoise.exists_uniform_kernel_quartic
    ternaryNoiseWeight (by intro x; norm_num [ternaryNoiseWeight]) (by norm_num [ternaryNoiseWeight])
  have hsite : ∀ f : Fin 3 → ℝ,
      (∑ x, ternaryNoiseWeight x * (∑ y, ternaryNoiseKernel θ x y * f y)^4) ≤
      (∑ x, ternaryNoiseWeight x * (f x)^2)^2 := hq
  obtain ⟨C,hC,hsmall⟩ := exists_ternary_bucket_bound θ ℓ r hθ hθ1 hℓ hℓ1 hr hsite
  obtain ⟨R,hR,δ,hδ,H⟩ := GaussianHash.near_pairs_of_noisy_pairs_of_bucket_bound D C ε hC.le hε
  refine ⟨R,hR,δ,hδ,?_⟩
  intro E _ _ _ _ _ n f G hnear
  let X := Fin n → Fin 3
  let μ (x : X) := if G x then tensorWordMass ternaryNoiseWeight x else 0
  let ν (z : X × X) := if G z.1 ∧ G z.2 then ternaryWordPairMass ℓ z else 0
  have hμ (x : X) : 0 ≤ μ x := by
    dsimp only [μ]
    split <;> simp [ternaryWordMass_nonneg]
  have hμ1 : ∑ x, μ x ≤ 1 := by
    rw [← ternaryWordMass_total n]
    apply Finset.sum_le_sum
    intro x _
    dsimp only [μ]
    split <;> simp [ternaryWordMass_nonneg]
  have hν (z : X × X) : 0 ≤ ν z := by
    dsimp only [ν]
    split <;> simp [ternaryWordPairMass_nonneg ℓ hℓ hℓ1.le]
  have hlocal (A : Finset X) :
      finitePairEventMass ν (fun q => q.1 ∈ A ∧ q.2 ∈ A) ≤
        C * finiteSubsetMass μ A * √(finiteSubsetMass μ A) + r * finiteSubsetMass μ A := by
    have hh := hsmall n (fun x => x ∈ A ∧ G x)
    dsimp only at hh
    have hm : (∑ x, if x ∈ A ∧ G x then tensorWordMass ternaryNoiseWeight x else 0) =
        finiteSubsetMass μ A := by
      unfold finiteSubsetMass
      have hs := Finset.sum_subset (f := fun x : X =>
        if x ∈ A ∧ G x then tensorWordMass ternaryNoiseWeight x else 0) (Finset.subset_univ A)
        (fun x _ hx => by simp [hx])
      rw [← hs]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hg : G x <;> simp [μ, hx, hg]
    have hh' :
        (∑ x : X, ∑ y : X, if (x ∈ A ∧ G x) ∧ (y ∈ A ∧ G y) then
          tensorWordMass ternaryNoiseWeight x * tensorWordNoise (ternaryNoiseKernel ℓ) x y else 0) ≤
          C * (∑ x : X, if x ∈ A ∧ G x then tensorWordMass ternaryNoiseWeight x else 0) *
            √(∑ x : X, if x ∈ A ∧ G x then tensorWordMass ternaryNoiseWeight x else 0) +
          r * (∑ x : X, if x ∈ A ∧ G x then tensorWordMass ternaryNoiseWeight x else 0) := by
      convert hh using 1
      · apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        by_cases he : (x ∈ A ∧ G x) ∧ (y ∈ A ∧ G y) <;> simp [he]
      · congr 2 <;> first
        | (apply Finset.sum_congr rfl; intro x _; by_cases he : x ∈ A ∧ G x <;> simp [he])
        | (congr 1; apply Finset.sum_congr rfl; intro x _; by_cases he : x ∈ A ∧ G x <;> simp [he])
    rw [hm] at hh'
    convert hh' using 1
    unfold finitePairEventMass
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
      by_cases hgx : G x <;> by_cases hgy : G y <;> simp [hx,hy,hgx,hgy,ν,ternaryWordPairMass]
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
    by_cases hd : ‖f z.1-f z.2‖ ≤ R <;> simp [μ,hgx,hgy,hd,independentTernaryWordPairMass]

#print axioms qualitative_ternary_near_pair_transfer_on
end Green17

