module
public import Green17.PhaseWitnessMass
public import Green17.BernoulliOverlapEvent
public import Green17.BernoulliMismatch
public import Green17.BernoulliDegree
public import Green17.VoteGoodEdges

/-! Persistence and final thinning to one fixed global phase. -/
public section
open scoped BigOperators
namespace Green17
namespace FixedPhaseThinning
open Classical

theorem inner_scale_right {A : Type*} [Fintype A]
    (w : A → ℝ) (f q : A → ℂ) (c : ℂ) :
    finiteWeightedInner w f (fun a => c * q a) = star c * finiteWeightedInner w f q := by
  unfold finiteWeightedInner
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [star_mul]
  ring

theorem inner_sub_right {A : Type*} [Fintype A]
    (w : A → ℝ) (f q r : A → ℂ) :
    finiteWeightedInner w f (fun a => q a - r a) =
      finiteWeightedInner w f q - finiteWeightedInner w f r := by
  simp only [finiteWeightedInner, star_sub, mul_sub, Finset.sum_sub_distrib]

theorem norm_inner_canonical_product {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S]
    (σ : S) (w : (J → S) → ℝ) (f : (J → S) → ℂ) (P : J → S → ℂ)
    (hP : ∀ i, ‖P i σ‖ = 1) :
    ‖finiteWeightedInner w f (fun x => ∏ i, canonicalPhase σ (P i) (x i))‖ =
      ‖finiteWeightedInner w f (wordProductTest P)‖ := by
  let c := ∏ i, star (P i σ)
  have hc : ‖c‖ = 1 := by simp [c, norm_prod,hP]
  have h : (fun x : J → S => ∏ i, canonicalPhase σ (P i) (x i)) =
      fun x => c * wordProductTest P x := by
    funext x
    simp only [canonicalPhase, Finset.prod_mul_distrib, c, wordProductTest, mul_comm]
  rw [h, inner_scale_right, norm_mul, norm_star, hc, one_mul]

/-- A witness whose anchored-coordinate distance is at most r² loses at most
r in absolute correlation when replaced by the fixed phase. -/
theorem phase_overlap_transfer {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S]
    (σ : S) (w : J → S → ℝ) (f : (J → S) → ℂ)
    (P G : J → S → ℂ) (r : ℝ)
    (hw : ∀ i v, 0 ≤ w i v) (hw1 : ∀ i, ∑ v, w i v = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hP : ∀ i v, ‖P i v‖ = 1)
    (hG : ∀ i v, ‖G i v‖ = 1) (hr : 0 ≤ r)
    (hclose : canonicalPhaseDistanceSq σ P G ≤ r^2) :
    let W := fun x : J → S => ∏ i, w i (x i)
    ‖finiteWeightedInner W f (wordProductTest P)‖ ≤
      ‖finiteWeightedInner W f (wordProductTest G)‖ + r := by
  dsimp only
  let W (x : J → S) := ∏ i, w i (x i)
  let P' (x : J → S) := ∏ i, canonicalPhase σ (P i) (x i)
  let G' (x : J → S) := ∏ i, canonicalPhase σ (G i) (x i)
  obtain ⟨c,hc,hD⟩ := canonicalPhase_product_distance_le σ w P G hw hw1 hP hG
  let PC (x : J → S) := c * P' x
  have hW (x : J → S) : 0 ≤ W x := Finset.prod_nonneg fun i _ => hw i _
  have he : ∑ x, W x * ‖f x‖^2 ≤ 1 := by
    rw [← wordProductMass_total w hw1]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hW x)
      (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hf x) 2)
  have hd : ‖finiteWeightedInner W f PC - finiteWeightedInner W f G'‖ ≤ r := by
    rw [← inner_sub_right]
    apply (sq_le_sq₀ (norm_nonneg _) hr).1
    have H := finiteWeightedInner_norm_sq_le_weightedSq W f (fun a => PC a - G' a) hW
    refine H.trans ?_
    refine (mul_le_of_le_one_left (Finset.sum_nonneg fun x _ => mul_nonneg (hW x) (sq_nonneg _)) he).trans ?_
    exact hD.trans hclose
  have hp : ‖finiteWeightedInner W f PC‖ = ‖finiteWeightedInner W f (wordProductTest P)‖ := by
    unfold PC
    rw [inner_scale_right,norm_mul,norm_star,hc,one_mul]
    exact norm_inner_canonical_product σ W f P (fun i => hP i σ)
  have hg : ‖finiteWeightedInner W f G'‖ = ‖finiteWeightedInner W f (wordProductTest G)‖ :=
    norm_inner_canonical_product σ W f G (fun i => hG i σ)
  rw [← hp, ← hg]
  let A := finiteWeightedInner W f PC
  let B := finiteWeightedInner W f G'
  calc
    ‖A‖ = ‖B+(A-B)‖ := by rw [add_sub_cancel]
    _ ≤ ‖B‖ + ‖A-B‖ := norm_add_le _ _
    _ ≤ ‖B‖ + r := add_le_add_right hd _


variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]

theorem phase_slice_transfer (k : Finset I) (σ : S) (w : I → S → ℝ)
    (f : (I → S) → ℂ) (P G : I → S → ℂ) (z : {i : I // i ∉ k} → S) (r : ℝ)
    (hw : ∀ i v, 0 ≤ w i v) (hw1 : ∀ i, ∑ v, w i v = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hP : ∀ i v, ‖P i v‖ = 1)
    (hG : ∀ i v, ‖G i v‖ = 1) (hr : 0 ≤ r)
    (hd : maskedPhaseDistance k σ P G ≤ r^2) :
    phaseSliceScore (fun i => i ∈ k) w f P z ≤
      phaseSliceScore (fun i => i ∈ k) w f G z + r := by
  let J := {i : I // i ∈ k}
  let : Fintype J := Subtype.fintype (fun i => i ∈ k)
  have hD : canonicalPhaseDistanceSq σ (fun i : J => P i.val) (fun i : J => G i.val) =
      maskedPhaseDistance k σ P G := by
    unfold canonicalPhaseDistanceSq maskedPhaseDistance
    convert Finset.sum_coe_sort k (fun i => ∑ a, ‖canonicalPhase σ (P i) a -
      canonicalPhase σ (G i) a‖^2) using 1
    congr 1
    exact congrArg (fun h : Fintype J => @Finset.univ J h) (Subsingleton.elim _ _)
  unfold phaseSliceScore
  exact phase_overlap_transfer σ (fun i : J => w i.val) (maskSlice (fun i => i ∈ k) f z)
    (fun i => P i.val) (fun i => G i.val) r (fun i => hw i.val) (fun i => hw1 i.val)
    (fun _ => hf _) (fun i => hP i.val) (fun i => hG i.val) hr (hD.trans_le hd)

@[expose] def thinMask (m : Finset I) (b : m → Bool) : Finset I :=
  (Finset.univ.filter fun i => b i = true).image Subtype.val

omit [Fintype I] in
theorem thinMask_subset (m : Finset I) (b : m → Bool) : thinMask m b ⊆ m := by
  intro i hi
  rcases Finset.mem_image.mp hi with ⟨j,_,rfl⟩
  exact j.property

omit [Fintype I] in
theorem thinMask_distance_eq (m : Finset I) (b : m → Bool) (σ : S)
    (P G : I → S → ℂ) :
    maskedPhaseDistance (thinMask m b) σ P G =
      ∑ i : m, if b i then ∑ s, ‖canonicalPhase σ (P i.val) s -
        canonicalPhase σ (G i.val) s‖^2 else 0 := by
  unfold maskedPhaseDistance thinMask
  rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h), Finset.sum_filter]

omit [Fintype I] in
theorem thinMask_distance_mean (m : Finset I) (σ : S) (P G : I → S → ℂ) (γ : ℝ) :
    (∑ b : m → Bool, bernoulliWeight (fun _ => γ) b *
      maskedPhaseDistance (thinMask m b) σ P G) = γ * maskedPhaseDistance m σ P G := by
  let d (i : I) : ℝ := ∑ s, ‖canonicalPhase σ (P i) s - canonicalPhase σ (G i) s‖^2
  change _ = γ * ∑ i ∈ m, d i
  rw [← Finset.sum_coe_sort m d, Finset.mul_sum]
  simp_rw [thinMask_distance_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have H (b : m → Bool) : bernoulliWeight (fun _ => γ) b *
      (if b i then d i.val else 0) =
      ((if b i then (1:ℝ) else 0) * bernoulliWeight (fun _ => γ) b) * d i.val := by
    cases b i <;> simp [mul_comm]
  change (∑ b : m → Bool, bernoulliWeight (fun _ => γ) b *
    (if b i then d i.val else 0)) = _
  simp_rw [H]
  rw [← Finset.sum_mul, bernoulli_weighted_indicator]


/-- Fresh letters outside the child, keeping the previously frozen parent
letters fixed. -/
@[expose] noncomputable def freshPhaseMass (m k : Finset I)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (G : I → S → ℂ)
    (a : {i : I // i ∉ m} → S) (ε : ℝ) : ℝ :=
  letI : Fintype ↥m := Subtype.fintype (fun i : I => i ∈ m)
  ∑ b : {i : ↥m // i.val ∉ k} → S,
    if ε ≤ phaseSliceScore (fun i => i ∈ k) w f G
        (maskComposeOutside (fun i => i ∈ m) (fun i => i ∈ k) a b)
    then ∏ i, w i.val.val (b i) else 0

theorem freshPhaseMass_nonneg (m k : Finset I)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (G : I → S → ℂ)
    (a : {i : I // i ∉ m} → S) (ε : ℝ) (hw : ∀ i s, 0 ≤ w i s) :
    0 ≤ freshPhaseMass m k w f G a ε := by
  unfold freshPhaseMass
  apply Finset.sum_nonneg
  intro b _
  split
  · exact Finset.prod_nonneg fun i _ => hw i.val.val (b i)
  · exact le_rfl

theorem freshPhaseMass_le (m k : Finset I) (hkm : k ⊆ m) (σ : S)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (P G : I → S → ℂ)
    (a : {i : I // i ∉ m} → S) (ε : ℝ)
    (hε : 0 ≤ ε) (hw : ∀ i v, 0 ≤ w i v) (hw1 : ∀ i, ∑ v, w i v = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hP : ∀ i v, ‖P i v‖ = 1) (hG : ∀ i v, ‖G i v‖ = 1)
    (hcor : ε ≤ phaseSliceScore (fun i => i ∈ m) w f P a)
    (hd : maskedPhaseDistance k σ P G ≤ (ε/4)^2) :
    ε/2 ≤ freshPhaseMass m k w f G a (ε/4) := by
  let : Fintype ↥m := Subtype.fintype (fun i : I => i ∈ m)
  have H := nested_phase_persistence m k hkm w f P a ε hε hw hw1 hf hP hcor
  unfold freshPhaseMass
  refine H.trans (Finset.sum_le_sum ?_)
  intro b _
  let z := maskComposeOutside (fun i => i ∈ m) (fun i => i ∈ k) a b
  let μ := ∏ i, w i.val.val (b i)
  have hμ : 0 ≤ μ := Finset.prod_nonneg fun i _ => hw i.val.val (b i)
  change (if ε/2 ≤ phaseSliceScore (fun i => i ∈ k) w f P z then μ else 0) ≤
    if ε/4 ≤ phaseSliceScore (fun i => i ∈ k) w f G z then μ else 0
  by_cases hb : ε/2 ≤ phaseSliceScore (fun i => i ∈ k) w f P z
  · have H' := phase_slice_transfer k σ w f P G z (ε/4) hw hw1 hf hP hG (by positivity) hd
    have hG' : ε/4 ≤ phaseSliceScore (fun i => i ∈ k) w f G z := by linarith
    rw [ite_eq_left hb, ite_eq_left hG']
  · rw [ite_eq_right hb]
    split <;> first | exact hμ | exact le_rfl

/-- Thin a parent's free coordinates independently by γ, then draw fresh
exterior letters. Fixing the single reference phase G costs at most a
factor two in conditional mass and reduces the overlap threshold to ε/4. -/
theorem thin_fixed_phase_mass (m : Finset I) (σ : S)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (P G : I → S → ℂ)
    (a : {i : I // i ∉ m} → S) (ε K γ : ℝ)
    (hε : 0 < ε) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hw : ∀ i v, 0 ≤ w i v) (hw1 : ∀ i, ∑ v, w i v = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hP : ∀ i v, ‖P i v‖ = 1) (hG : ∀ i v, ‖G i v‖ = 1)
    (hcor : ε ≤ phaseSliceScore (fun i => i ∈ m) w f P a)
    (hd : maskedPhaseDistance m σ P G ≤ K) (hγK : γ*K ≤ (ε/4)^2 / 2) :
    ε/4 ≤ ∑ b : m → Bool, bernoulliWeight (fun _ => γ) b *
      freshPhaseMass m (thinMask m b) w f G a (ε/4) := by
  let μ (b : m → Bool) := bernoulliWeight (fun _ => γ) b
  let D (b : m → Bool) := maskedPhaseDistance (thinMask m b) σ P G
  let t := (ε/4)^2
  have hμ (b : m → Bool) : 0 ≤ μ b :=
    bernoulliWeight_nonneg _ (fun _ => hγ) (fun _ => hγ1) b
  have hD (b : m → Bool) : 0 ≤ D b := by
    unfold D maskedPhaseDistance
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun s _ => sq_nonneg _
  have ht : 0 < t := by dsimp [t]; positivity
  have hmean : ∑ b, μ b * D b ≤ t/2 := by
    change (∑ b : m → Bool, bernoulliWeight (fun _ => γ) b *
      maskedPhaseDistance (thinMask m b) σ P G) ≤ _
    rw [thinMask_distance_mean]
    exact (mul_le_mul_of_nonneg_left hd hγ).trans hγK
  have hbad : (∑ b, if t < D b then μ b else 0) ≤ 1/2 := by
    have H := VoteGoodEdges.finite_markov_bound μ D t (t/2) hμ hD ht hmean
    convert H using 1
    field_simp [ht.ne']
  have htot : (∑ b, if D b ≤ t then μ b else 0) +
      (∑ b, if t < D b then μ b else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← sum_bernoulliWeight (fun (_ : m) => γ)]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : D b ≤ t
    · simp [h,not_lt_of_ge h,μ]
    · simp [h,lt_of_not_ge h,μ]
  have hmass : 1/2 ≤ ∑ b, if D b ≤ t then μ b else 0 := by linarith
  calc
    ε/4 = (ε/2) * (1/2) := by ring
    _ ≤ (ε/2) * (∑ b, if D b ≤ t then μ b else 0) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro b _
      by_cases hb : D b ≤ t
      · rw [ite_eq_left hb, mul_comm (ε/2)]
        exact mul_le_mul_of_nonneg_left
          (freshPhaseMass_le m (thinMask m b) (thinMask_subset m b) σ w f P G a ε hε.le
            hw hw1 hf hP hG hcor hb) (hμ b)
      · rw [ite_eq_right hb, mul_zero]
        exact mul_nonneg (hμ b) (freshPhaseMass_nonneg _ _ w f G a _ hw)


/-- Mass of final exteriors whose overlap with the one fixed reference is
at least ε. -/
@[expose] noncomputable def phaseExteriorMass (k : Finset I)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (G : I → S → ℂ) (ε : ℝ) : ℝ :=
  ∑ z : {i : I // i ∉ k} → S,
    if ε ≤ phaseSliceScore (fun i => i ∈ k) w f G z
    then ∏ i, w i.val (z i) else 0

theorem sum_freshPhaseMass_eq (m k : Finset I) (hkm : k ⊆ m)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (G : I → S → ℂ) (ε : ℝ) :
    (∑ a : {i : I // i ∉ m} → S, (∏ i, w i.val (a i)) *
      freshPhaseMass m k w f G a ε) = phaseExteriorMass k w f G ε := by
  let p (z : {i : I // i ∉ k} → S) := ε ≤ phaseSliceScore (fun i => i ∈ k) w f G z
  have H := maskOutside_sum_compose (fun i => i ∈ m) (fun i => i ∈ k) (fun _ h => hkm h)
    w (fun z => if p z then (1:ℝ) else 0)
  simp only [mul_ite,mul_one,mul_zero] at H
  unfold freshPhaseMass phaseExteriorMass
  exact H

/-- Eq. (19) thinning: starting from many parent outside words that admit
a good witness within canonical distance K of the same reference phase G,
both suffixes may be sampled unconditionally. The overlap on the child is
with G itself, not an exterior-dependent phase. -/
theorem frequentPhaseMass_thin_fixed (m : Finset I) (σ : S)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (G : I → S → ℂ) (ε K γ : ℝ)
    (hε : 0 < ε) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hw : ∀ i v, 0 ≤ w i v) (hw1 : ∀ i, ∑ v, w i v = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hG : ∀ i v, ‖G i v‖ = 1)
    (hγK : γ*K ≤ (ε/4)^2 / 2) :
    frequentPhaseMass m σ w f G ε K * (ε/4) ≤
      ∑ b : m → Bool, bernoulliWeight (fun _ => γ) b *
        phaseExteriorMass (thinMask m b) w f G (ε/4) := by
  let A := {i : I // i ∉ m} → S
  let μ (a : A) := ∏ i, w i.val (a i)
  let ν (b : m → Bool) := bernoulliWeight (fun _ => γ) b
  let T (a : A) := ∃ P : UnitPhaseWord I S,
    ε ≤ phaseSliceScore (fun i => i ∈ m) w f P.val a ∧ maskedPhaseDistance m σ G P.val ≤ K
  let F (a : A) (b : m → Bool) := freshPhaseMass m (thinMask m b) w f G a (ε/4)
  have h (a : A) : (if T a then ε/4 else 0) ≤ ∑ b, ν b * F a b := by
    by_cases hT : T a
    · rw [ite_eq_left hT]
      obtain ⟨P,hP,hD⟩ := hT
      have same : maskedPhaseDistance m σ P.val G = maskedPhaseDistance m σ G P.val := by
        unfold maskedPhaseDistance
        simp only [norm_sub_rev]
      exact thin_fixed_phase_mass m σ w f P.val G a ε K γ hε hγ hγ1 hw hw1 hf
        P.property hG hP (same.trans_le hD) hγK
    · rw [ite_eq_right hT]
      apply Finset.sum_nonneg
      intro b _
      exact mul_nonneg (bernoulliWeight_nonneg _ (fun _ => hγ) (fun _ => hγ1) _)
        (freshPhaseMass_nonneg _ _ w f G a _ hw)
  calc
    _ = ∑ a : A, μ a * (if T a then ε/4 else 0) := by
      unfold frequentPhaseMass
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      by_cases he : T a <;> simp [T,μ] at he ⊢
    _ ≤ ∑ a : A, μ a * ∑ b, ν b * F a b :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a)
        (Finset.prod_nonneg fun i _ => hw i.val (a i))
    _ = ∑ b, ν b * ∑ a : A, μ a * F a b := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      rw [show (∑ a : A, μ a * F a b) = phaseExteriorMass (thinMask m b) w f G (ε/4)
        from sum_freshPhaseMass_eq m (thinMask m b) (thinMask_subset m b) w f G (ε/4)]


/-- The thinning rate can be chosen positive using only the overlap
threshold and the distance bound. -/
theorem exists_positive_thinning_rate (ε K : ℝ) (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ γ*K ≤ (ε/4)^2/2 := by
  let M := max 1 K
  let t := (ε/4)^2/2
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left ..)
  have ht : 0 < t := by dsimp [t]; positivity
  let γ := min 1 (t/M)
  have hγ : 0 < γ := lt_min zero_lt_one (div_pos ht hM)
  refine ⟨γ,hγ,min_le_left ..,?_⟩
  calc
    γ*K ≤ γ*M := mul_le_mul_of_nonneg_left (le_max_right 1 K) hγ.le
    _ ≤ t := (le_div_iff₀ hM).mp (min_le_right _ _)

#print axioms exists_positive_thinning_rate
#print axioms frequentPhaseMass_thin_fixed

#print axioms thin_fixed_phase_mass
#print axioms phase_overlap_transfer
#print axioms phase_slice_transfer
#print axioms thinMask_distance_mean
end FixedPhaseThinning
end Green17

