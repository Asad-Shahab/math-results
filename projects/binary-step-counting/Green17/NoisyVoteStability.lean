module
public import Green17.EdgeVoteError
public import Green17.NoisyVoteMoments

/-! Concrete vote stability for noisy Boolean masks and their intersections. -/
public section
open scoped BigOperators
namespace Green17
namespace NoisyVoteStability
open Classical VotingBessel FiniteVote VoteMismatchGeometry VertexVoteError EdgeVoteError NoisyVoteMoments
variable {I L : Type*} [Fintype I] [DecidableEq I]

@[expose] noncomputable def noisyVote (p ℓ : ℝ) (F : I → (I → Bool) → L)
    (d : L → L → ℝ) (E : (I → Bool) → (I → Bool) → Prop) (a : I → Bool) : I → L :=
  vote (noisyMaskMass p ℓ a) (fun i x => x i) (E a) F d

theorem concrete_vote_error (p ℓ M : ℝ) (F : I → (I → Bool) → L)
    (d : L → L → ℝ) (E : (I → Bool) → (I → Bool) → Prop) (a c : I → Bool)
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ℓ) (he1 : ℓ < 1)
    (hd : 0 < avg (noisyMaskMass p ℓ a) (indicator (E a)))
    (hM : 0 ≤ M) (hb : ∀ x y, 0 ≤ d x y ∧ d x y ≤ M)
    (ht : ∀ x y z, d x z ≤ 2 * (d x y + d z y)) :
    let w := noisyMaskMass p ℓ a
    let k := (1-ℓ)*p
    selfError (fun i x => x i) F d (noisyVote p ℓ F d E a) c ≤
      (8 * avg w (fun x => indicator (E a) x * mismatch (fun i x => x i) F d c x) + 4*M) /
        (k * avg w (indicator (E a))) := by
  dsimp only
  have hn i := noisyBitMean_mem p ℓ a i hp hp1 he he1
  exact vote_error_le_scaled _ _ _ _ _ (noisyBitMean p ℓ a) _ M c
    (fun x => noisyMaskMass_nonneg p ℓ a x hp hp1 he he1) (noisyMaskMass_total p ℓ a) hd
    (fun i => ⟨(hn i).1.trans_le (hn i).2.1, (hn i).2.2.1.trans_lt (hn i).2.2.2⟩)
    (mul_pos (sub_pos.mpr he1) hp) (fun i => (hn i).2.1)
    (noisyMask_bit_mean p ℓ a) (noisyMask_bit_pair_mean p ℓ a) hM hb ht

theorem noisy_vote_difference_le (p ℓ M H : ℝ) (F : I → (I → Bool) → L)
    (d : L → L → ℝ) (E : (I → Bool) → (I → Bool) → Prop) (a c : I → Bool)
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ℓ) (he1 : ℓ < 1)
    (hda : 0 < avg (noisyMaskMass p ℓ a) (indicator (E a)))
    (hdc : 0 < avg (noisyMaskMass p ℓ c) (indicator (E c)))
    (hM : 0 ≤ M) (hb : ∀ x y, 0 ≤ d x y ∧ d x y ≤ M)
    (hObs : let W := noisyIntersectionMass p ℓ a c
      let G := fun q : (I → Bool) × (I → Bool) => E a q.1 ∧ E c q.2
      avg W (fun q => indicator G q * observedLoss (fun i x => x i) d
        (noisyVote p ℓ F d E a) (noisyVote p ℓ F d E c) q.1 q.2) ≤ avg W (indicator G) * H) :
    let k := ((1-ℓ)*p)^2
    let deg := avg (noisyMaskMass p ℓ a) (indicator (E a)) * avg (noisyMaskMass p ℓ c) (indicator (E c))
    (∑ i, d (noisyVote p ℓ F d E a i) (noisyVote p ℓ F d E c i)) ≤
      H / (k/2) + (4 * (1/deg-1) / k)*M := by
  dsimp only
  let W := noisyIntersectionMass p ℓ a c
  let G := fun q : (I → Bool) × (I → Bool) => E a q.1 ∧ E c q.2
  let b (i : I) (q : (I → Bool) × (I → Bool)) := q.1 i && q.2 i
  let loss (i : I) := d (noisyVote p ℓ F d E a i) (noisyVote p ℓ F d E c i)
  let k := ((1-ℓ)*p)^2
  have hk : 0 < k := sq_pos_of_pos (mul_pos (sub_pos.mpr he1) hp)
  have hm : avg W (indicator G) =
      avg (noisyMaskMass p ℓ a) (indicator (E a)) * avg (noisyMaskMass p ℓ c) (indicator (E c)) :=
    product_condition_mass _ _ _ _
  have hd : 0 < avg W (indicator G) := hm ▸ mul_pos hda hdc
  have hobs' : avg W (fun q => indicator G q * ∑ i, bit b i q * loss i) ≤
      avg W (indicator G) * H := by
    apply le_trans _ hObs
    apply le_of_eq
    apply avg_congr
    intro q
    rw [show (∑ i, bit b i q * loss i) = _ from
      intersection_reveal_match (fun i x => x i) d _ _ q]
  have hni i := noisyIntersectionMean_mem p ℓ a c i hp hp1 he he1
  have hi : @indicator _ G (fun x => Classical.propDecidable (G x)) = indicator G := by
    funext q
    by_cases h : G q <;> simp [indicator,h]
  have hd' : 0 < avg W (@indicator _ G (fun x => Classical.propDecidable (G x))) := by rwa [hi]
  have hobs'' : avg W (fun q => @indicator _ G (fun x => Classical.propDecidable (G x)) q *
      ∑ i, bit b i q * loss i) ≤ avg W (@indicator _ G (fun x => Classical.propDecidable (G x))) * H := by
    rwa [hi]
  have H' := total_loss_from_conditional_observation W b G loss
    (fun i => noisyBitMean p ℓ a i * noisyBitMean p ℓ c i) k M H
    (fun q => noisyIntersectionMass_nonneg p ℓ a c q hp hp1 he he1)
    (noisyIntersectionMass_total p ℓ a c) hd'
    (fun i => ⟨hk.trans_le (hni i).2.1, (hni i).2.2⟩)
    hk (fun i => (hni i).2.1) (noisyIntersection_bit_mean p ℓ a c)
    (noisyIntersection_bit_pair_mean p ℓ a c) hM (fun i => hb _ _) hobs''
  rwa [hi,hm] at H'

#print axioms concrete_vote_error
#print axioms noisy_vote_difference_le
end NoisyVoteStability
end Green17
