module
public import Green17.TernaryTransfer
public import Green17.SwapInverseBase
public import Green17.UncoloredTailWord
public import Green17.OptionTailComposition
public import Green17.HalfActionPartition

/-! A positive expected restricted swap score implies a positive measure of
product-correlation witnesses, conditional only on the stated swap inverse. -/

public section
open scoped BigOperators
namespace Green17
open Classical

@[expose] noncomputable def optionExpectedSwap {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (a : ℝ) (w : I → S → ℝ) (f : (I → S) → ℂ) : ℝ :=
  ∑ o : I → Option S, (∏ i, halfOutputMass (w i) a (o i)) *
    wordSwapEnergy (fun i : HalfActive o => w i.val) (halfActiveSlice o f) (halfActiveSlice o f)

theorem optionExpectedSwap_productWitness (τ a : ℝ) (hτ : 0 < τ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hinv : SwapBandInverse (√(τ/2))) :
    ∃ l d μ : ℝ, 0 < l ∧ l ≤ a ∧ 0 < d ∧ 0 < μ ∧
      ∀ {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
        (w : I → S → ℝ) (f : (I → S) → ℂ),
        (∀ i x, 0 < w i x) → (∀ i, ∑ x, w i x = 1) → (∀ x, ‖f x‖ ≤ 1) →
        τ ≤ optionExpectedSwap a w f →
        μ ≤ ∑ b : BernoulliRestriction I S,
          if hasWordProductOverlap (fun i : {i : I // b.1 i = true} => w i.val)
            (maskSlice (fun i => b.1 i = true) f b.2) d
          then bernoulliRestrictionMass l w b else 0 := by
  classical
  let q := √(τ/2)
  have hq : 0 < q := by dsimp [q]; positivity
  let B := (√q)⁻¹
  have hB : 0 < B := inv_pos.mpr (Real.sqrt_pos.mpr hq)
  obtain ⟨p,L,hp,hp1,hL,H⟩ := hinv B hB
  let K := (τ/2)*(q*L)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨a*p,√(K/4),K/2,mul_pos ha hp,mul_le_of_le_one_right ha.le hp1,
    by positivity,by positivity,?_⟩
  intro I S _ _ _ _ w f hw hw1 hf hswap
  let W (o : I → Option S) (i : HalfActive o) := w i.val
  let F (o : I → Option S) := halfActiveSlice o f
  let E (o : I → Option S) := wordL2Energy (W o) (F o)
  let X (o : I → Option S) := wordSwapEnergy (W o) (F o) (F o)
  let P (o : I → Option S) := bernoulliMaskOverlapSq p (W o) (F o)
  let μ (o : I → Option S) := ∏ i, halfOutputMass (w i) a (o i)
  have hw0 i x : 0 ≤ w i x := (hw i x).le
  have hμ (o : I → Option S) : 0 ≤ μ o := by
    apply Finset.prod_nonneg
    intro i _
    cases o i with
    | none => exact ha.le
    | some x => exact mul_nonneg (sub_nonneg.mpr ha1) (hw0 i x)
  have hμ1 : ∑ o, μ o = 1 :=
    wordProductMass_total (fun i => halfOutputMass (w i) a) (fun i => halfOutputMass_total _ _ (hw1 i))
  have hE1 (o : I → Option S) : E o ≤ 1 := by
    have h := wordL2Energy_bound (W o) (F o) (fun i => hw0 i.val) (fun i => hw1 i.val) 1
      (fun _ => hf _)
    simpa only [one_pow] using h
  have hX (o : I → Option S) : X o ≤ 1 := by
    have he : 0 ≤ E o := wordL2Energy_nonneg (W o) (F o) (fun i => hw0 i.val)
    exact (wordSwapEnergy_le_norm_products (W o) (F o) (F o) (fun i => hw0 i.val)).trans
      (by calc E o * E o ≤ 1*1 := mul_le_mul (hE1 o) (hE1 o) he zero_le_one; norm_num)
  have hmass : τ/2 ≤ ∑ o, if τ/2 ≤ X o then μ o else 0 := by
    have h := finite_mass_of_large_score μ X 1 τ hμ hμ1 hX (by norm_num) hτ.le hswap
    simpa using h
  have hnon (o : I → Option S) : 0 ≤ P o := by
    rw [show P o = bernoulliMaskOverlapSq p (W o) (F o) from rfl,bernoulliMaskOverlapSq_eq_restrictionSum]
    exact Finset.sum_nonneg fun r _ =>
      mul_nonneg (bernoulliRestrictionMass_nonneg p hp.le hp1 _ (fun i => hw0 i.val) r)
        (wordProductOverlapSq_nonneg _ _ (fun i => hw0 i.val.val) (fun i => hw1 i.val.val))
  have hsection (o : I → Option S) (hx : τ/2 ≤ X o) : q*L ≤ P o := by
    have hXn : 0 ≤ X o := wordSwapEnergy_nonneg _ _ _ (fun i => hw0 i.val)
    have hqrt : q ≤ √(X o) := Real.sqrt_le_sqrt hx
    have hqe : q ≤ E o := hqrt.trans (sqrt_wordSwapEnergy_le_L2 (W o) (F o) (fun i => hw0 i.val))
    have he : 0 < E o := hq.trans_le hqe
    let k := (√(E o))⁻¹
    let G (x : HalfActive o → S) := (k : ℂ)*F o x
    have hk : 0 < k := inv_pos.mpr (Real.sqrt_pos.mpr he)
    have hkB : k ≤ B := inv_anti₀ (Real.sqrt_pos.mpr hq) (Real.sqrt_le_sqrt hqe)
    have hG (x : HalfActive o → S) : ‖G x‖ ≤ B := by
      dsimp only [G]
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
      exact (mul_le_of_le_one_right hk.le (hf _)).trans hkB
    have hu := normalizedSwap_scale_unit (W o) (F o) (fun i => hw0 i.val) he
    have hs : q ≤ HalfSwapState.normalizedSwap (W o) (F o) := by
      unfold HalfSwapState.normalizedSwap
      apply (le_div_iff₀ he).2
      exact (mul_le_of_le_one_right hq.le (hE1 o)).trans hqrt
    have hGs : q ≤ HalfSwapState.normalizedSwap (W o) G := by
      unfold HalfSwapState.normalizedSwap at ⊢
      rw [show wordL2Energy (W o) G = 1 from hu.1,div_one,
        show wordSwapEnergy (W o) G G = (HalfSwapState.normalizedSwap (W o) (F o))^2 from hu.2]
      rwa [Real.sqrt_sq (normalizedSwap_nonneg (W o) (F o) (fun i => hw0 i.val))]
    have hh := H (HalfActive o) S (W o) G (fun i => hw i.val) (fun i => hw1 i.val) hG hu.1 hGs
    change L ≤ bernoulliMaskOverlapSq p (W o) (fun x => (k:ℂ)*F o x) at hh
    rw [bernoulliMaskOverlapSq_scale (W o) (F o) k p hk.ne'
      (fun i => hw0 i.val) (fun i => hw1 i.val)] at hh
    have hke : k^2 = (E o)⁻¹ := by dsimp [k]; rw [inv_pow,Real.sq_sqrt he.le]
    rw [hke,inv_mul_eq_div] at hh
    exact (mul_le_mul_of_nonneg_right hqe hL.le).trans
      (by simpa only [mul_comm] using (le_div_iff₀ he).mp hh)
  have hav : K ≤ ∑ o, μ o * P o := by
    calc
      _ ≤ (∑ o, if τ/2 ≤ X o then μ o else 0)*(q*L) :=
        mul_le_mul_of_nonneg_right hmass (mul_nonneg hq.le hL.le)
      _ ≤ _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro o _
        by_cases hx : τ/2 ≤ X o
        · rw [ite_eq_left hx]
          exact mul_le_mul_of_nonneg_left (hsection o hx) (hμ o)
        · rw [ite_eq_right hx,zero_mul]
          exact mul_nonneg (hμ o) (hnon o)
  have hmerge :
      (∑ o, μ o * P o) = bernoulliMaskOverlapSq (a*p) w f := by
    simp_rw [show ∀ o, P o = ∑ b : I → Option S, (∏ i, halfOutputMass (w i) p (b i)) *
      optionWordOverlapSq w f (fun i => (o i).or (b i)) from
        fun o => (optionMerge_expectedOverlapSq p w f o hw1).symm]
    rw [bernoulliMaskOverlapSq_eq_optionSum]
    exact uncoloredTailWord_expectation w hw1 a p (optionWordOverlapSq w f)
  rw [hmerge] at hav
  have hap : a*p ≤ 1 := (mul_le_of_le_one_right ha.le hp1).trans ha1
  have HH := bernoulliOverlap_witness_mass_of_le_density (a*p) (a*p) 1 K (by positivity)
    le_rfl hap w f hw0 hw1 (by norm_num) hf hK hav
  simpa using HH


theorem bernoulli_finset_expectation {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (a : ℝ) (w : I → S → ℝ) (F : FinsetRestriction I S → ℝ) :
    (∑ r : BernoulliRestriction I S, bernoulliRestrictionMass a w r *
      F (asFinsetRestriction r)) =
      ∑ m : Finset I, mixtureMaskMass a m *
        ∑ z : {i : I // i ∉ m} → S, outsideWeight m w z * F ⟨m,z⟩ := by
  rw [Fintype.sum_sigma]
  apply Fintype.sum_equiv (boolKeptEquiv I)
  intro b
  let E : {i : I // ¬b i = true} ≃ {i : I // i ∉ boolKeptFinset b} :=
    Equiv.subtypeEquivRight (fun i => not_congr (mem_boolKeptFinset b i).symm)
  let W (z : {i : I // i ∉ boolKeptFinset b} → S) :=
    outsideWeight (boolKeptFinset b) w z * F ⟨boolKeptFinset b,z⟩
  change _ = mixtureMaskMass a (boolKeptFinset b) * ∑ z, W z
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (wordReindex (S := S) E)
  intro z
  have hconst : (∏ i : I, if b i then a else 1-a) = mixtureMaskMass a (boolKeptFinset b) := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const, mixtureMaskMass, Finset.filter_not, boolKeptFinset]
  have hprod : outsideWeight (boolKeptFinset b) w (wordReindex E z) =
      ∏ i : {i : I // ¬b i = true}, w i.val (z i) :=
    wordReindex_prod E (fun i => w i.val) z
  have he : asFinsetRestriction (⟨b,z⟩ : BernoulliRestriction I S) =
    ⟨boolKeptFinset b, wordReindex E z⟩ := rfl
  simp only [W, bernoulliRestrictionMass, hconst, hprod, he, mul_assoc]

theorem ternary_restricted_swap_eq_optionExpectedSwap {I : Type*} [Fintype I] [DecidableEq I]
    (a : ℝ) (f : (I → Sym3) → ℂ) :
    uniformRestrictionSwapMean a f = optionExpectedSwap a symUniform f := by
  let G (m : FinsetRestriction I Sym3) :=
    wordSwapEnergy symUniform (freezeOutside m.1 f m.2) (freezeOutside m.1 f m.2)
  have h := bernoulli_finset_expectation a (symUniform : I → Sym3 → ℝ) G
  change _ = _ at h
  rw [show uniformRestrictionSwapMean a f = _ from h.symm]
  unfold optionExpectedSwap
  apply Fintype.sum_equiv (optionRestrictionEquiv I Sym3).symm
  intro r
  have H := halfOutputMass_restrictionAsOption (symUniform : I → Sym3 → ℝ) a r
  change _ = (∏ i, halfOutputMass (symUniform i) a (restrictionAsOption r i)) * _
  rw [H]
  congr 1
  let m := boolKeptFinset r.1
  let e : {i : I // r.1 i = true} ≃ ↥m :=
    Equiv.subtypeEquivRight (fun i => (mem_boolKeptFinset r.1 i).symm)
  let k (x : {i : I // r.1 i = true} → Sym3) := maskSlice (fun i => r.1 i = true) f r.2 x
  let y := (asFinsetRestriction r).2
  have heq : freezeOutside m f y = fun x => k ((wordReindex e).symm x) := by
    funext x
    unfold freezeOutside k maskSlice
    congr 1
    funext i
    change (if hi : i ∈ m then x ⟨i,hi⟩ else y ⟨i,hi⟩) =
      (if hi : r.1 i = true then (wordReindex e).symm x ⟨i,hi⟩ else r.2 ⟨i,hi⟩)
    by_cases hi : i ∈ m
    · have hi' := (mem_boolKeptFinset r.1 i).mp hi
      rw [dite_eq_left hi,dite_eq_left hi']
      rfl
    · have hi' : ¬r.1 i = true := fun hz => hi ((mem_boolKeptFinset r.1 i).mpr hz)
      rw [dite_eq_right hi,dite_eq_right hi']
      rfl
  have hs := wordSwapEnergy_reindex e symUniform k k
  have hs' : wordSwapEnergy symUniform (freezeOutside m f y) (freezeOutside m f y) =
      wordSwapEnergy symUniform k k := by
    rw [heq]
    exact hs
  change wordSwapEnergy symUniform (freezeOutside m f y) (freezeOutside m f y) = _
  rw [hs']
  -- The option restriction equivalence recovers the original slice, up to
  -- relabeling the two subtypes that denote the same active coordinates.
  let o := restrictionAsOption r
  have hpred (i : I) : (o i).isNone = true ↔ r.1 i = true := by
    unfold o restrictionAsOption
    by_cases hi : r.1 i = true <;> simp [hi]
  let e' : HalfActive o ≃ {i : I // r.1 i = true} :=
    Equiv.subtypeEquivRight hpred
  have hslice : k = fun x => halfActiveSlice o f ((wordReindex e').symm x) := by
    funext x
    unfold k halfActiveSlice maskSlice
    congr 1
    funext i
    change (if hi : r.1 i = true then x ⟨i,hi⟩ else r.2 ⟨i,hi⟩) =
      (if hi : (o i).isNone = true then (wordReindex e').symm x ⟨i,hi⟩
        else optionOutsideLetter (o i) hi)
    by_cases hi : r.1 i = true
    · rw [dite_eq_left hi,dite_eq_left ((hpred i).2 hi)]
      rfl
    · have hn : ¬(o i).isNone = true := fun hz => hi ((hpred i).1 hz)
      rw [dite_eq_right hi,dite_eq_right hn]
      have ho : o i = some (r.2 ⟨i,hi⟩) := by simp [o,restrictionAsOption,hi]
      symm
      exact optionOutsideLetter_of_some hn ho
  rw [hslice]
  exact wordSwapEnergy_reindex e' symUniform _ _

/-- Conditional on the swap inverse band, the precise finite ternary
correlation-to-restricted-swap theorem produces local product witnesses. -/
theorem ternary_correlation_productWitness_of_swapInverse
    (hinv : ∀ q : ℝ, 0 < q → SwapBandInverse q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ l d μ : ℝ, 0 < l ∧ l < 1 ∧ 0 < d ∧ 0 < μ ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (f g h : (I → Sym3) → ℂ),
        (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
        ε ≤ ‖tensorCorr ternaryBaseMass g f h‖ →
        μ ≤ ∑ b : BernoulliRestriction I Sym3,
          if hasWordProductOverlap symUniform (maskSlice (fun i => b.1 i = true) f b.2) d
          then bernoulliRestrictionMass l symUniform b else 0 := by
  obtain ⟨a,ha,ha1,H⟩ := ternary_correlation_to_restricted_swap
  let τ := ε^128
  have hτ : 0 < τ := pow_pos hε _
  obtain ⟨l,d,μ,hl,hla,hd,hμ,Hw⟩ :=
    optionExpectedSwap_productWitness τ a hτ ha ha1.le (hinv _ (by positivity))
  refine ⟨l,d,μ,hl,hla.trans_lt ha1,hd,hμ,?_⟩
  intro I _ _ f g h hf hg hh hcor
  have hswap : τ ≤ optionExpectedSwap a symUniform f := by
    rw [← ternary_restricted_swap_eq_optionExpectedSwap]
    exact (pow_le_pow_left₀ hε.le hcor 128).trans (H f g h hf hg hh)
  exact Hw (I := I) (S := Sym3) symUniform f (fun _ _ => by norm_num [symUniform])
    (by intro i; simp [symUniform,Sym3]) hf hswap

end Green17
