module
public import Green17.TernaryNearPairGood
public import Green17.NearPairCenter

/-! Mean noisy closeness yields many admissible ternary fibers, and a good
center drawn from the original labels in every successful fiber. -/
public section
open scoped BigOperators
open MeasureTheory
namespace Green17
open Classical

theorem qualitative_ternary_good_center (ℓ D ε : ℝ)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (n : ℕ) (f : (Fin n → Fin 3) → E) (G : (Fin n → Fin 3) → Prop),
        ε ≤ finitePairEventMass (ternaryWordPairMass ℓ)
          (fun q => G q.1 ∧ G q.2 ∧ ‖f q.1-f q.2‖ ≤ D) →
        ∃ a, G a ∧ δ ≤ ∑ b, if G b ∧ ‖f a-f b‖ ≤ R then
          tensorWordMass ternaryNoiseWeight b else 0 := by
  obtain ⟨R,hR,δ,hδ,H⟩ := qualitative_ternary_near_pair_transfer_on ℓ D ε hℓ hℓ1 hε
  refine ⟨R,hR,δ,hδ,?_⟩
  intro E _ _ _ _ _ n f G hnear
  exact exists_center_of_independent_close (tensorWordMass ternaryNoiseWeight) G
    (fun x y => ‖f x-f y‖ ≤ R) δ ternaryWordMass_nonneg (ternaryWordMass_total n).le
    hδ (H n f G hnear)

theorem ternaryNoiseKernel_total (ℓ : ℝ) (x : Fin 3) :
    (∑ y, ternaryNoiseKernel ℓ x y) = 1 := by
  unfold ternaryNoiseKernel
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ x), ← Finset.mul_sum]
  have h : (∑ y : Fin 3, ternaryNoiseWeight y) = 1 := by norm_num [ternaryNoiseWeight]
  rw [h]
  ring

theorem ternaryWordNoise_total (ℓ : ℝ) {n : ℕ} (x : Fin n → Fin 3) :
    (∑ y, tensorWordNoise (ternaryNoiseKernel ℓ) x y) = 1 := by
  unfold tensorWordNoise
  rw [← Fintype.prod_sum (fun i y => ternaryNoiseKernel ℓ (x i) y)]
  simp only [ternaryNoiseKernel_total,Finset.prod_const_one]

theorem ternaryWordPairMass_total (ℓ : ℝ) (n : ℕ) :
    (∑ q : (Fin n → Fin 3) × (Fin n → Fin 3), ternaryWordPairMass ℓ q) = 1 := by
  unfold ternaryWordPairMass
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ternaryWordNoise_total, mul_one]
  exact ternaryWordMass_total n

theorem ternaryWordPair_event_le_one (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) {n : ℕ}
    (P : ((Fin n → Fin 3) × (Fin n → Fin 3)) → Prop) :
    finitePairEventMass (ternaryWordPairMass ℓ) P ≤ 1 := by
  unfold finitePairEventMass
  rw [← ternaryWordPairMass_total ℓ n]
  apply Finset.sum_le_sum
  intro q _
  by_cases h : P q <;> simp [h,ternaryWordPairMass_nonneg ℓ hℓ hℓ1 q]

/-- If a [0,1]-valued quantity has mean at least ε, the parent mass of
sites with value at least ε/2 is at least ε/2.  Only the upper bound 1
is needed for the proof. -/
theorem mean_le_mass_of_half_threshold {P : Type*} [Fintype P]
    (μ Q : P → ℝ) (ε : ℝ) (hμ : ∀ p, 0 ≤ μ p) (hμ1 : ∑ p, μ p = 1)
    (hε : 0 ≤ ε) (hQ : ∀ p, Q p ≤ 1) (hmean : ε ≤ ∑ p, μ p * Q p) :
    ε/2 ≤ ∑ p, if ε/2 ≤ Q p then μ p else 0 := by
  have H : (∑ p, μ p * Q p) ≤
      (∑ p, if ε/2 ≤ Q p then μ p else 0) + ε/2 := by
    calc
      _ ≤ ∑ p, ((if ε/2 ≤ Q p then μ p else 0) + μ p * (ε/2)) := by
        apply Finset.sum_le_sum
        intro p _
        by_cases h : ε/2 ≤ Q p
        · rw [ite_eq_left h]
          have h1 := mul_le_mul_of_nonneg_left (hQ p) (hμ p)
          have h2 : 0 ≤ μ p * (ε/2) := mul_nonneg (hμ p) (by positivity)
          linarith
        · rw [ite_eq_right h, zero_add]
          exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (hμ p)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hμ1, one_mul]
  linarith


@[expose] noncomputable def ternaryGoodNearMass {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (ℓ D : ℝ) (f : (Fin n → Fin 3) → E) (G : (Fin n → Fin 3) → Prop) : ℝ :=
  finitePairEventMass (ternaryWordPairMass ℓ)
    (fun q => G q.1 ∧ G q.2 ∧ ‖f q.1-f q.2‖ ≤ D)

@[expose] noncomputable def ternaryGoodBallMass {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (R : ℝ) (f : (Fin n → Fin 3) → E) (G : (Fin n → Fin 3) → Prop)
    (a : Fin n → Fin 3) : ℝ :=
  ∑ b, if G b ∧ ‖f a-f b‖ ≤ R then tensorWordMass ternaryNoiseWeight b else 0

/-- The constants are independent of the finite family and of the individual
fiber dimensions. The centers themselves belong to their respective Good sets. -/
theorem qualitative_ternary_family_good_center (ℓ D ε : ℝ)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {P E : Type} [Fintype P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (n : P → ℕ) (μ : P → ℝ) (f : (p : P) → (Fin (n p) → Fin 3) → E)
        (G : (p : P) → (Fin (n p) → Fin 3) → Prop),
        (∀ p, 0 ≤ μ p) → (∑ p, μ p = 1) →
        ε ≤ (∑ p, μ p * ternaryGoodNearMass ℓ D (f p) (G p)) →
        (ε/2 ≤ ∑ p, if ε/2 ≤ ternaryGoodNearMass ℓ D (f p) (G p) then μ p else 0) ∧
        (∀ p, ε/2 ≤ ternaryGoodNearMass ℓ D (f p) (G p) →
          ∃ a, G p a ∧ δ ≤ ternaryGoodBallMass R (f p) (G p) a) := by
  obtain ⟨R,hR,δ,hδ,H⟩ := qualitative_ternary_good_center ℓ D (ε/2) hℓ hℓ1 (by positivity)
  refine ⟨R,hR,δ,hδ,?_⟩
  intro P E _ _ _ _ _ _ n μ f G hμ hμ1 hmean
  constructor
  · exact mean_le_mass_of_half_threshold μ _ ε hμ hμ1 hε.le
      (fun p => ternaryWordPair_event_le_one ℓ hℓ hℓ1.le _) hmean
  · intro p hp
    exact H (n p) (f p) (G p) hp

#print axioms qualitative_ternary_good_center
#print axioms qualitative_ternary_family_good_center

end Green17

