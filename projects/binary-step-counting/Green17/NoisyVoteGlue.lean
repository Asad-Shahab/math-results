module
public import Green17.NoisyVoteStability

/-! Dimension-free deterministic election bounds from bounded two- and
three-path neighborhood statistics. -/
public section
open scoped BigOperators
namespace Green17
namespace NoisyVoteStability
open Classical VotingBessel FiniteVote VoteMismatchGeometry VertexVoteError EdgeVoteError NoisyVoteMoments
variable {I L : Type*} [Fintype I] [DecidableEq I]
local notation "W" => I → Bool

@[expose] noncomputable def Dg (p ℓ : ℝ) (E : W → W → Prop) (a : W) : ℝ :=
  avg (noisyMaskMass p ℓ a) (indicator (E a))

@[expose] noncomputable def twoPathCost (p ℓ : ℝ) (F : I → W → L)
    (d : L → L → ℝ) (E : W → W → Prop) (a : W) : ℝ :=
  avg (noisyMaskMass p ℓ a) (fun b => indicator (E a) b *
    avg (noisyMaskMass p ℓ a) (fun c => indicator (E a) c * mismatch (fun i x => x i) F d b c))

@[expose] noncomputable def crossPathCost (p ℓ : ℝ) (F : I → W → L)
    (d : L → L → ℝ) (E : W → W → Prop) (a c : W) : ℝ :=
  avg (noisyIntersectionMass p ℓ a c) (fun q =>
    indicator (fun q : W × W => E a q.1 ∧ E c q.2) q * mismatch (fun i x => x i) F d q.1 q.2)

theorem Dg_le_one (p ℓ : ℝ) (E : W → W → Prop) (a : W)
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ℓ) (he1 : ℓ < 1) : Dg p ℓ E a ≤ 1 := by
  rw [← avg_const (noisyMaskMass p ℓ a) (noisyMaskMass_total p ℓ a) (1 : ℝ)]
  exact avg_mono _ _ _ (fun x => noisyMaskMass_nonneg p ℓ a x hp hp1 he he1)
    (fun x => by by_cases h : E a x <;> simp [indicator,h])

theorem selfError_le_of_consistency (p ℓ M D a₀ : ℝ) (F : I → W → L)
    (d : L → L → ℝ) (E : W → W → Prop) (a : W)
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ℓ) (he1 : ℓ < 1)
    (ha₀ : 0 < a₀) (hd : a₀ ≤ Dg p ℓ E a) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hb : ∀ x y, 0 ≤ d x y ∧ d x y ≤ M)
    (ht : ∀ x y z, d x z ≤ 2 * (d x y + d z y))
    (hE : ∀ x, E a x → mismatch (fun i x => x i) F d a x ≤ D) :
    selfError (fun i x => x i) F d (noisyVote p ℓ F d E a) a ≤
      (8*D+4*M)/(((1-ℓ)*p)*a₀) := by
  let w := noisyMaskMass p ℓ a
  let k := (1-ℓ)*p
  let g := Dg p ℓ E a
  have hg : 0 < g := ha₀.trans_le hd
  have hk : 0 < k := mul_pos (sub_pos.mpr he1) hp
  have H := concrete_vote_error p ℓ M F d E a a hp hp1 he he1 hg hM hb ht
  dsimp only at H
  have hcost : avg w (fun x => indicator (E a) x * mismatch (fun i x => x i) F d a x) ≤ D := by
    calc
      _ ≤ avg w (fun x => indicator (E a) x * D) := by
        apply avg_mono _ _ _ (fun x => noisyMaskMass_nonneg p ℓ a x hp hp1 he he1)
        intro x
        by_cases hx : E a x
        · simpa [indicator,hx] using hE x hx
        · simp [indicator,hx]
      _ = g * D := avg_mul_const _ _ _
      _ ≤ D := mul_le_of_le_one_left hD (Dg_le_one p ℓ E a hp hp1 he he1)
  have H' : selfError (fun i x => x i) F d (noisyVote p ℓ F d E a) a ≤
      (8*D+4*M)/(k*g) := H.trans (div_le_div_of_nonneg_right (by linarith) (mul_nonneg hk.le hg.le))
  exact H'.trans (div_le_div_of_nonneg_left (by positivity) (mul_pos hk ha₀)
    (mul_le_mul_of_nonneg_left hd hk.le))

theorem avg_selfError_le (p ℓ M U a₀ : ℝ) (F : I → W → L)
    (d : L → L → ℝ) (E : W → W → Prop) (a : W)
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ℓ) (he1 : ℓ < 1)
    (ha₀ : 0 < a₀) (hd : a₀ ≤ Dg p ℓ E a) (hU : 0 ≤ U)
    (hM : 0 ≤ M) (hb : ∀ x y, 0 ≤ d x y ∧ d x y ≤ M)
    (ht : ∀ x y z, d x z ≤ 2 * (d x y + d z y))
    (hpath : twoPathCost p ℓ F d E a ≤ U) :
    avg (noisyMaskMass p ℓ a) (fun x => indicator (E a) x *
      selfError (fun i x => x i) F d (noisyVote p ℓ F d E a) x) ≤
      (8*U+4*M)/(((1-ℓ)*p)*a₀) := by
  let w := noisyMaskMass p ℓ a
  let k := (1-ℓ)*p
  let g := Dg p ℓ E a
  have hg : 0 < g := ha₀.trans_le hd
  have hk : 0 < k := mul_pos (sub_pos.mpr he1) hp
  have H := average_vote_error_le w (fun i x => x i) (E a) F d k M
    (fun x => noisyMaskMass_nonneg p ℓ a x hp hp1 he he1) hg hk
    (fun x => concrete_vote_error p ℓ M F d E a x hp hp1 he he1 hg hM hb ht)
  change _ ≤ (8 * twoPathCost p ℓ F d E a + 4*M*g) / (k*g) at H
  have hm := mul_le_of_le_one_right (by positivity : 0 ≤ 4*M)
    (Dg_le_one p ℓ E a hp hp1 he he1)
  have H' := H.trans (div_le_div_of_nonneg_right
    (show 8*twoPathCost p ℓ F d E a+4*M*g ≤ 8*U+4*M by linarith)
    (mul_nonneg hk.le hg.le))
  exact H'.trans (div_le_div_of_nonneg_left (by positivity) (mul_pos hk ha₀)
    (mul_le_mul_of_nonneg_left hd hk.le))

theorem good_edge_vote_bound (p ℓ M U V a₀ : ℝ) (F : I → W → L)
    (d : L → L → ℝ) (E : W → W → Prop) (a c : W)
    (hp : 0 < p) (hp1 : p < 1) (he : 0 ≤ ℓ) (he1 : ℓ < 1)
    (ha₀ : 0 < a₀) (hda : a₀ ≤ Dg p ℓ E a) (hdc : a₀ ≤ Dg p ℓ E c)
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hM : 0 ≤ M) (hb : ∀ x y, 0 ≤ d x y ∧ d x y ≤ M)
    (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ 2 * (d x y + d z y))
    (ha : twoPathCost p ℓ F d E a ≤ U) (hc : twoPathCost p ℓ F d E c ≤ U)
    (hV' : crossPathCost p ℓ F d E a c ≤ V) :
    let k := (1-ℓ)*p
    let S := (8*U+4*M)/(k*a₀)
    let H := 4*(2*S+V)/a₀^2
    (∑ i, d (noisyVote p ℓ F d E a i) (noisyVote p ℓ F d E c i)) ≤
      H / (k^2/2) + (4 * (1/a₀^2) / k^2)*M := by
  dsimp only
  let k := (1-ℓ)*p
  let S := (8*U+4*M)/(k*a₀)
  let H := 4*(2*S+V)/a₀^2
  let w := noisyMaskMass p ℓ a
  let v := noisyMaskMass p ℓ c
  let ga := noisyVote p ℓ F d E a
  let gc := noisyVote p ℓ F d E c
  let u := avg w (fun x => indicator (E a) x * selfError (fun i x => x i) F d ga x)
  let z := avg v (fun x => indicator (E c) x * selfError (fun i x => x i) F d gc x)
  let aD := Dg p ℓ E a
  let cD := Dg p ℓ E c
  have aD₀ : 0 < aD := ha₀.trans_le hda
  have cD₀ : 0 < cD := ha₀.trans_le hdc
  have aD₁ : aD ≤ 1 := Dg_le_one p ℓ E a hp hp1 he he1
  have cD₁ : cD ≤ 1 := Dg_le_one p ℓ E c hp hp1 he he1
  have hmin : a₀^2 ≤ aD*cD := by rw [pow_two]; exact mul_le_mul hda hdc ha₀.le aD₀.le
  have hk : 0 < k := mul_pos (sub_pos.mpr he1) hp
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hu : u ≤ S := avg_selfError_le p ℓ M U a₀ F d E a hp hp1 he he1 ha₀ hda hU hM hb ht ha
  have hz : z ≤ S := avg_selfError_le p ℓ M U a₀ F d E c hp hp1 he he1 ha₀ hdc hU hM hb ht hc
  have hleft := mul_le_mul hu cD₁ cD₀.le hS
  have hright := mul_le_mul aD₁ hz (show 0 ≤ z from by
    apply avg_nonneg _ _ (fun x => noisyMaskMass_nonneg p ℓ c x hp hp1 he he1)
    intro x
    by_cases hx : E c x
    · simp only [indicator,hx,ite_true,one_mul]
      apply Finset.sum_nonneg
      intro i _
      split <;> simp [(hb _ _).1]
    · simp [indicator,hx]) (by norm_num : 0 ≤ (1:ℝ))
  have havg := average_observed_vote_difference_le w v (E a) (E c) (fun i x => x i)
    F d ga gc (fun x => noisyMaskMass_nonneg p ℓ a x hp hp1 he he1)
    (fun x => noisyMaskMass_nonneg p ℓ c x hp hp1 he he1) (fun x y => (hb x y).1) hs ht
  have hO : _ ≤ (aD*cD)*H := havg.trans (show
      4*(u*cD + crossPathCost p ℓ F d E a c + aD*z) ≤ (aD*cD)*H by
    calc
      _ ≤ 4*(2*S+V) := by linarith
      _ = (a₀^2)*H := by dsimp only [H]; field_simp [ha₀.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hmin hH)
  have hcond : avg (noisyIntersectionMass p ℓ a c)
    (indicator (fun q : W × W => E a q.1 ∧ E c q.2)) = aD*cD :=
      product_condition_mass w v (E a) (E c)
  rw [← hcond] at hO
  have HH := noisy_vote_difference_le p ℓ M H F d E a c hp hp1 he he1 aD₀ cD₀ hM hb hO
  dsimp only at HH
  apply HH.trans
  change H/(k^2/2)+(4*(1/(aD*cD)-1)/k^2)*M ≤ H/(k^2/2)+(4*(1/a₀^2)/k^2)*M
  have hh : 1/(aD*cD) ≤ 1/a₀^2 := one_div_le_one_div_of_le (sq_pos_of_pos ha₀) hmin
  gcongr
  linarith

#print axioms selfError_le_of_consistency
#print axioms good_edge_vote_bound
end NoisyVoteStability
end Green17
