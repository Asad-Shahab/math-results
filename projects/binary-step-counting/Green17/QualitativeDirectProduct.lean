module
public import Green17.VotePathGlobalBounds
public import Green17.NoisyVoteGlue
public import Green17.GlobalVoteCenter
public import Green17.DirectProductMismatch

/-! Qualitative direct-product test: local consistency on the random shared
mask implies nonnegligible agreement with one global array. -/
public section
open scoped BigOperators
namespace Green17
open Classical VoteBridge VoteMismatchGeometry NoisyVoteStability NoisyVoteMoments
open EdgeVoteError VotingBessel

private theorem dg_eq {n : ℕ} (p ℓ : ℝ) (E : Word n → Word n → Prop) (a : Word n) :
    Dg p ℓ E a = VoteGoodEdges.degree (tensorWordNoise (bitNoiseKernel p ℓ)) E a := by
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : E a b <;> simp [indicator,h,noisyMaskMass,tensorWordNoise,ProductVoteMoments.wordMass]

private theorem twoPath_eq {n : ℕ} {L : Type*} (p ℓ : ℝ) (F : Fin n → Word n → L)
    (d : L → L → ℝ) (E : Word n → Word n → Prop) (a : Word n) :
    twoPathCost p ℓ F d E a =
      twoVoteLoss (tensorWordNoise (bitNoiseKernel p ℓ)) E (mismatch (fun i x => x i) F d) a := by
  simp only [twoPathCost, avg, twoVoteLoss]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  by_cases hb : E a b <;> by_cases hc : E a c <;> simp [indicator,hb,hc,noisyMaskMass,tensorWordNoise,ProductVoteMoments.wordMass,mul_assoc]

private theorem crossPath_eq {n : ℕ} {L : Type*} (p ℓ : ℝ) (F : Fin n → Word n → L)
    (d : L → L → ℝ) (E : Word n → Word n → Prop) (a c : Word n) (h : E a c) :
    crossPathCost p ℓ F d E a c =
      threeVoteLoss (tensorWordNoise (bitNoiseKernel p ℓ)) E (mismatch (fun i x => x i) F d) (a,c) := by
  simp only [crossPathCost, avg, threeVoteLoss, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hx : E a x <;> by_cases hy : E c y <;> simp [indicator,h,hx,hy,noisyIntersectionMass,noisyMaskMass,tensorWordNoise,ProductVoteMoments.wordMass]

private theorem squared_triangle {L : Type*} [NormedAddCommGroup L] (x y z : L) :
    ‖x-z‖^2 ≤ 2*(‖x-y‖^2+‖z-y‖^2) := by
  rw [norm_sub_rev z y]
  have h : ‖x-z‖ ≤ ‖x-y‖+‖y-z‖ := by
    rw [show x-z=(x-y)+(y-z) by abel]
    exact norm_add_le _ _
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖x-y‖-‖y-z‖)]

/-- Noisy consistency on common coordinates gives one global label array.
Every chosen global label is drawn from one of the original labels at the
same coordinate. Constants are uniform in both dimensions. -/
theorem qualitative_direct_product_of_noisy_on
    (p ℓ M T ε : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (he : 0 ≤ ℓ) (he1 : ℓ < 1) (hM : 0 ≤ M) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ C δ : ℝ, 0 < δ ∧
    ∀ {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
      (n : ℕ) (F : Word n → Fin n → L) (Good : Word n → Prop)
      (_hbound : ∀ i (x y : Word n), ‖F x i - F y i‖^2 ≤ M),
      ε ≤ finitePairEventMass (biasedWordPairMass p ℓ)
        (fun q => Good q.1 ∧ Good q.2 ∧ (∑ i, if q.1 i = true ∧ q.2 i = true then ‖F q.1 i-F q.2 i‖^2 else 0) ≤ T) →
      ∃ g : Fin n → L, (∀ i, ∃ a, g i = F a i) ∧ δ ≤ ∑ b : Word n,
        if Good b ∧ (∑ i ∈ Finset.univ.filter (fun i => b i = true), ‖g i-F b i‖^2) ≤ C
        then bernoulliWordMass p b else 0 := by
  let γ₂ := localCond (localTwo p ℓ) true true true
  let γ₃ := localCond (localThree p ℓ) true (true,true) true
  have hγ₂ : 0 < γ₂ := localTwo_on_pos p ℓ hp hp1 he he1
  have hγ₃ : 0 < γ₃ := localThree_on_pos p ℓ hp hp1 he he1
  let a₀ := ε/8
  have ha₀ : 0 < a₀ := by positivity
  let U₀ := (2*(4*T)/γ₂+4*M/γ₂+1)/a₀
  let V₀ := (2*(12*T)/γ₃+4*M/γ₃+1)/a₀
  have hU₀ : 0 ≤ U₀ := by positivity
  have hV₀ : 0 ≤ V₀ := by positivity
  let k := (1-ℓ)*p
  have hk : 0 < k := mul_pos (sub_pos.mpr he1) hp
  let S := (8*U₀+4*M)/(k*a₀)
  let H := 4*(2*S+V₀)/a₀^2
  let D := H/(k^2/2)+(4*(1/a₀^2)/k^2)*M
  have hD : 0 ≤ D := by positivity
  let J := (8*T+4*M)/(k*a₀)
  obtain ⟨R,hR,δ,hδ,center⟩ := qualitative_global_vote_center p ℓ D (3*ε/8) hp hp1 he he1 hD (by positivity)
  refine ⟨2*(R^2+J),δ,hδ,?_⟩
  intro L _ _ _ n F Good hb hcons
  let F' : Fin n → Word n → L := fun i a => F a i
  let d (x y : L) := min M (‖x-y‖^2)
  let B (i : Fin n) (x : Word n) := x i
  let Δ := mismatch B F' d
  let E (a b : Word n) := Good a ∧ Good b ∧ Δ a b ≤ T
  have h0 (x y : L) : 0 ≤ d x y := le_min hM (sq_nonneg _)
  have hu (x y : L) : d x y ≤ M := min_le_left _ _
  have hs (x y : L) : d x y = d y x := by dsimp [d]; rw [norm_sub_rev]
  have ht (x y z : L) : d x z ≤ 2*(d x y+d z y) := by
    by_cases hx : M ≤ ‖x-y‖^2
    · have hx' : d x y = M := min_eq_left hx
      rw [hx']
      linarith [hu x z,h0 z y]
    · by_cases hz : M ≤ ‖z-y‖^2
      · have hz' : d z y = M := min_eq_left hz
        rw [hz']
        linarith [hu x z,h0 x y]
      · have hx' : d x y = ‖x-y‖^2 := min_eq_right (le_of_not_ge hx)
        have hz' : d z y = ‖z-y‖^2 := min_eq_right (le_of_not_ge hz)
        rw [hx',hz']
        exact (min_le_right _ _).trans (squared_triangle x y z)
  have hsym (a b : Word n) : E a b ↔ E b a := by
    unfold E Δ
    rw [mismatch_symm B F' d hs a b]
    tauto
  have heq (a b : Word n) : Δ a b =
      ∑ i, if a i = true ∧ b i = true then ‖F a i - F b i‖^2 else 0 := by
    unfold Δ mismatch observedLoss
    apply Finset.sum_congr rfl
    intro i _
    by_cases hh : a i = true ∧ b i = true <;> simp [d,B,F',hh,min_eq_right (hb i a b)]
  have hcons' : ε ≤ finitePairEventMass (biasedWordPairMass p ℓ) (fun q => E q.1 q.2) := by
    simpa only [E,heq] using hcons
  let K := tensorWordNoise (bitNoiseKernel p ℓ) (n := n)
  let G (a : Word n) := a₀ ≤ VoteGoodEdges.degree K E a ∧ twoVoteLoss K E Δ a ≤ U₀
  have hGood (a : Word n) (h : G a) : Good a := by
    by_contra hn
    have he0 : VoteGoodEdges.degree K E a = 0 := by
      simp [VoteGoodEdges.degree,E,hn]
    have hh := h.1
    rw [he0] at hh
    exact ha₀.not_ge hh
  let V (a : Word n) := noisyVote p ℓ F' d E a
  have hv (a : Word n) (i : Fin n) : ∃ x : Word n, V a i = F x i :=
    ⟨FiniteVote.source (noisyMaskMass p ℓ a) B (E a) F' d i, rfl⟩
  have hdval (i : Fin n) (a b : Word n) : d (V a i) (V b i) = ‖V a i-V b i‖^2 := by
    obtain ⟨x,hx⟩ := hv a i
    obtain ⟨y,hy⟩ := hv b i
    rw [hx,hy]
    exact min_eq_right (hb i x y)
  have hself (a : Word n) (ha : G a) :
      (∑ i ∈ Finset.univ.filter (fun i => a i = true), ‖V a i-F a i‖^2) ≤ J := by
    have hh := selfError_le_of_consistency p ℓ M T a₀ F' d E a hp hp1 he he1 ha₀
      ((dg_eq p ℓ E a).symm ▸ ha.1) hT hM (fun x y => ⟨h0 x y,hu x y⟩) ht (fun _ h => h.2.2)
    apply le_trans (le_of_eq ?_) hh
    simp only [selfError,observedLoss,and_self,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨x,hx⟩ := hv a i
    by_cases hi : a i = true
    · simp only [hi,ite_true,F']
      rw [hs]
      change ‖V a i-F a i‖^2 = d (V a i) (F a i)
      rw [hx]
      exact (min_eq_right (hb i x a)).symm
    · simp [hi]
  have hmass := biased_vote_select_good_edges p ℓ M T ε hp hp1 he he1 hM hT hε
    F' d E h0 hu hs ht (fun _ _ h => h.2.2) hsym hcons'
  change (3*ε)/8 ≤ finitePairEventMass (biasedWordPairMass p ℓ)
    (fun q => E q.1 q.2 ∧ G q.1 ∧ G q.2 ∧ threeVoteLoss K E Δ q ≤ V₀) at hmass
  have hnear : (3*ε)/8 ≤ finitePairEventMass (biasedWordPairMass p ℓ)
      (fun q => G q.1 ∧ G q.2 ∧ (∑ i, ‖V q.1 i-V q.2 i‖^2) ≤ D) := by
    apply hmass.trans
    apply VoteGoodEdges.edgeMass_mono _ _ _ _
      (bernoulliWordMass_nonneg p hp.le hp1.le)
      (fun a b => noisyMaskMass_nonneg p ℓ a b hp hp1 he he1)
    intro q hh
    refine ⟨hh.2.1,hh.2.2.1,?_⟩
    simp_rw [← hdval]
    exact good_edge_vote_bound p ℓ M U₀ V₀ a₀ F' d E q.1 q.2 hp hp1 he he1
      ha₀ ((dg_eq p ℓ E q.1).symm ▸ hh.2.1.1)
      ((dg_eq p ℓ E q.2).symm ▸ hh.2.2.1.1) hU₀ hV₀ hM (fun x y => ⟨h0 x y,hu x y⟩)
      hs ht ((twoPath_eq p ℓ F' d E q.1).symm ▸ hh.2.1.2)
      ((twoPath_eq p ℓ F' d E q.2).symm ▸ hh.2.2.1.2)
      ((crossPath_eq p ℓ F' d E q.1 q.2 hh.1).symm ▸ hh.2.2.2)
  obtain ⟨a,ha,hA⟩ := center n F V G J hself hnear
  refine ⟨V a,hv a,hA.trans ?_⟩
  apply Finset.sum_le_sum
  intro b _
  by_cases h : G b ∧ (∑ i ∈ Finset.univ.filter (fun i => b i = true), ‖V a i-F b i‖^2) ≤ 2*(R^2+J)
  · simp [h,hGood b h.1]
  · simp only [ite_eq_right h]
    split <;> simp [bernoulliWordMass_nonneg p hp.le hp1.le]

#print axioms qualitative_direct_product_of_noisy_on

theorem qualitative_direct_product_of_noisy
    (p ℓ M T ε : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (he : 0 ≤ ℓ) (he1 : ℓ < 1) (hM : 0 ≤ M) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ C δ : ℝ, 0 < δ ∧
    ∀ {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
      (n : ℕ) (F : Word n → Fin n → L)
      (_hbound : ∀ i (x y : Word n), ‖F x i - F y i‖^2 ≤ M),
      ε ≤ finitePairEventMass (biasedWordPairMass p ℓ)
        (fun q => (∑ i, if q.1 i = true ∧ q.2 i = true then ‖F q.1 i-F q.2 i‖^2 else 0) ≤ T) →
      ∃ g : Fin n → L, (∀ i, ∃ a, g i = F a i) ∧ δ ≤ ∑ b : Word n,
        if (∑ i ∈ Finset.univ.filter (fun i => b i = true), ‖g i-F b i‖^2) ≤ C
        then bernoulliWordMass p b else 0 := by
  obtain ⟨C,δ,hδ,H⟩ := qualitative_direct_product_of_noisy_on p ℓ M T ε hp hp1 he he1 hM hT hε
  refine ⟨C,δ,hδ,?_⟩
  intro L _ _ _ n F hb hcons
  simpa only [true_and] using H n F (fun _ => True) hb (by simpa only [true_and] using hcons)

#print axioms qualitative_direct_product_of_noisy

/-- Qualitative BKLM VI Theorem 12, using exact independent shared-mask
sampling and retaining actual input labels in the global array. -/
theorem qualitative_direct_product
    (p s M T ε : ℝ) (hs : 0 < s) (hsp : s < p) (hp1 : p < 1)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ C δ : ℝ, 0 < δ ∧
    ∀ {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
      (n : ℕ) (F : Word n → Fin n → L)
      (_hbound : ∀ i (x y : Word n), ‖F x i - F y i‖^2 ≤ M),
      ε ≤ (∑ a : Word n, ∑ b : Word n, ∑ c : Word n,
        if (∑ i, if a i = true ∧ b i = true ∧ c i = true then ‖F a i-F b i‖^2 else 0) ≤ T
        then ∏ i, directMaskForward p s (c i) (a i) (b i) else 0) →
      ∃ g : Fin n → L, (∀ i, ∃ a, g i = F a i) ∧ δ ≤ ∑ b : Word n,
        if (∑ i ∈ Finset.univ.filter (fun i => b i = true), ‖g i-F b i‖^2) ≤ C
        then bernoulliWordMass p b else 0 := by
  let ℓ := directMaskNoise p s
  let k := directMaskReverseRetain p s
  let K := 2*T/k+4*M/k
  let D := 2*(K+1)/ε
  have hk : 0 < k := (directMaskReverseRetain_mem p s hs hsp hp1).1
  obtain ⟨hℓ,hℓ1⟩ := directMaskNoise_mem p s hs hsp hp1
  obtain ⟨C,δ,hδ,HH⟩ := qualitative_direct_product_of_noisy p ℓ M D (ε/2) (hs.trans hsp) hp1
    hℓ.le hℓ1 hM (by positivity) (by positivity : 0 < ε/2)
  refine ⟨C,δ,hδ,?_⟩
  intro L _ _ _ n F hb hsuccess
  let w (a b : Word n) (i : Fin n) := if a i = true ∧ b i = true then ‖F a i-F b i‖^2 else 0
  have hw (a b : Word n) (i : Fin n) : 0 ≤ w a b i ∧ w a b i ≤ M := by
    dsimp only [w]
    split
    · exact ⟨sq_nonneg _,hb i a b⟩
    · exact ⟨le_rfl,hM⟩
  have hsupp (a b : Word n) (i : Fin n) (h : (a i && b i) = false) : w a b i = 0 := by
    cases ha : a i <;> cases hbb : b i <;> simp_all [w]
  have heq (a b c : Word n) :
      (∑ i, w a b i * realBit (c i)) =
      ∑ i, if a i = true ∧ b i = true ∧ c i = true then ‖F a i-F b i‖^2 else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    cases ha : a i <;> cases hbb : b i <;> cases hc : c i <;> simp [w,realBit,ha,hbb]
  have hN := directMask_success_to_noisy_endpoint p s M T ε hs hsp hp1 hM hT hε w hw hsupp
    (by simpa only [heq] using hsuccess)
  apply HH n F hb
  unfold finitePairEventMass
  rw [Fintype.sum_prod_type]
  exact hN

#print axioms qualitative_direct_product

end Green17
