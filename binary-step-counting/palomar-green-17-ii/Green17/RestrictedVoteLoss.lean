module
public import Green17.FiniteVote

/-! A finite vote is close on any chosen coordinates when its reference
is close in conditional expectation on the revealed coordinates. -/
public section
open scoped BigOperators
namespace Green17
namespace FiniteVote
open Classical VotingBessel VotingConsistency
variable {A I L : Type*} [Fintype A] [Nonempty A] [Fintype I]

omit [Fintype I] in
theorem restricted_vote_loss (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) (F : I → A → L) (d : L → L → ℝ)
    (a : A) (S : Finset I) (p : I → ℝ) (p₀ M H : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hw₁ : ∑ x, w x = 1)
    (hd : 0 < avg w (indicator E))
    (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hp₀ : 0 < p₀) (hlow : ∀ i, p₀ ≤ p i)
    (hmean : ∀ i, avg w (bit b i) = p i)
    (hind : ∀ i j, i ≠ j → avg w (fun x => bit b i x * bit b j x) = p i * p j)
    (hM : 0 ≤ M) (hbounded : ∀ x y, 0 ≤ d x y ∧ d x y ≤ M)
    (htri : ∀ x y z, d x z ≤ 2 * (d x y + d z y))
    (hH : avg w (fun x => indicator E x * ∑ i ∈ S, bit b i x * d (F i a) (F i x))
      ≤ avg w (indicator E) * H) :
    (∑ i ∈ S, d (F i a) (vote w b E F d i)) ≤
      (4 * H) / (p₀ / 2) + (4 * (1 / avg w (indicator E) - 1) / p₀) * M := by
  let J := ↥S
  let b' (i : J) := b i
  let F' (i : J) := F i
  let ref (i : J) := F i a
  let v (i : J) := vote w b E F d i
  let p' (i : J) := p i
  have hHT : (∑ i : J, avg w (fun x => indicator E x * bit b' i x * d (ref i) (F' i x)))
      ≤ avg w (indicator E) * H := by
    apply le_trans _ hH
    rw [← avg_sum]
    apply le_of_eq
    apply avg_congr
    intro x
    rw [Finset.mul_sum]
    simp only [mul_assoc,b',ref,F']
    exact Finset.sum_coe_sort S (fun i => indicator E x * (bit b i x * d (F i a) (F i x)))
  have hh := vote_loss_of_conditional_consistency w b' E F' ref v d p' p₀ M H
    hw hw₁ hd (fun i => hp i) hp₀ (fun i => hlow i) (fun i => hmean i)
    (fun i j hij => hind i j (fun h => hij (Subtype.ext h))) hM
    (fun i => hbounded _ _) htri (fun i => vote_optimal w b E F d i a) hHT
  change (∑ i : J, d (F i a) (vote w b E F d i)) ≤ _ at hh
  rwa [Finset.sum_coe_sort S (fun i => d (F i a) (vote w b E F d i))] at hh

omit [Nonempty A] in
/-- A conditional observation bound for arbitrary bounded coordinate losses,
not necessarily originating as the difference of a vote and a local label. -/
theorem total_loss_from_conditional_observation (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) (loss p : I → ℝ) (p₀ M H : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hw₁ : ∑ x, w x = 1)
    (hd : 0 < avg w (indicator E))
    (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hp₀ : 0 < p₀) (hlow : ∀ i, p₀ ≤ p i)
    (hmean : ∀ i, avg w (bit b i) = p i)
    (hind : ∀ i j, i ≠ j → avg w (fun x => bit b i x * bit b j x) = p i * p j)
    (hM : 0 ≤ M) (hloss : ∀ i, 0 ≤ loss i ∧ loss i ≤ M)
    (hH : avg w (fun x => indicator E x * ∑ i, bit b i x * loss i)
      ≤ avg w (indicator E) * H) :
    (∑ i, loss i) ≤ H / (p₀ / 2) + (4 * (1 / avg w (indicator E) - 1) / p₀) * M := by
  have hcond (i : I) : 0 ≤ condMean w b E i := by
    unfold condMean
    apply div_nonneg _ hd.le
    exact avg_nonneg w _ hw (fun x => mul_nonneg
      (by by_cases he : E x <;> simp [indicator,he])
      (by cases hb : b i x <;> simp [bit,hb]))
  have H' : (∑ i, condMean w b E i * loss i) ≤ H := by
    apply le_of_mul_le_mul_left _ hd
    rw [Finset.mul_sum]
    have hE : (∑ i, avg w (indicator E) * (condMean w b E i * loss i)) =
        avg w (fun x => indicator E x * ∑ i, bit b i x * loss i) := by
      simp only [Finset.mul_sum]
      rw [avg_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold condMean
      have e : avg w (fun x => indicator E x * (bit b i x * loss i)) =
          avg w (fun x => indicator E x * bit b i x) * loss i := by
        rw [← avg_mul_const]
        apply avg_congr
        intro x
        ring
      rw [e]
      field_simp [hd.ne']
    exact hE.trans_le hH
  exact loss_le_of_few_bad (fun i => condMean w b E i) loss _ M H _
    (by positivity) hcond hloss hM H'
    (card_low_condMean w b E p hw hw₁ hp hmean hind hd p₀ hp₀ hlow)

#print axioms restricted_vote_loss
#print axioms total_loss_from_conditional_observation
end FiniteVote
end Green17
