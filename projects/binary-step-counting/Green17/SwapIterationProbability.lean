module
public import Green17.SwapIterationStep

/-! Exact conditional and joint one-step success probabilities. -/
public section
open scoped BigOperators
namespace Green17

@[expose] def isGoodFrozenStep {I S : Type} [Fintype I] [Fintype S] [DecidableEq I]
    (s t : Finset I) (w : I → S → ℝ) (f G : (I → S) → ℂ) (r : ℕ) (C γ : ℝ)
    (z : {i : I // i ∉ agreementMask s t} → S) : Prop :=
  let m := agreementMask s t
  let w' : ↥m → S → ℝ := fun i => w i.1
  let f' := sliceMask m z f
  ∃ G' : (↥m → S) → ℂ,
    MaskRankLE (r+1) (pullMask m s) G' ∧
    (γ^2/8)*wordL2Energy w f/(C+γ^2/4+1) ≤ wordL2Energy w' f' ∧
    swapResidualPotential w f G C + γ^2/4 ≤ swapResidualPotential w' f' G' C ∧
    wordL2Energy w' (fun x => f' x-G' x) ≤ wordL2Energy w' f'

open Classical

/-- Conditional success probability given a high-box mask. -/
theorem frozen_step_success_mass {I S : Type} [Fintype I] [Fintype S] [DecidableEq I]
    (s t : Finset I) (w : I → S → ℝ) (f G : (I → S) → ℂ) (r : ℕ)
    (C γ B : ℝ) (hw : ∀ i a, 0 < w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (hC : 0 < C) (hγ : 0 < γ) (hB : 0 < B) (hf : ∀ x, ‖f x‖ ≤ B)
    (hfE : 0 < wordL2Energy w f) (hr : MaskRankLE r s G)
    (hD : wordL2Energy w (fun x => f x-G x) ≤ wordL2Energy w f)
    (hbig : γ*wordL2Energy w f ≤ √(wordSwapEnergy w (fun x => f x-G x) (fun x => f x-G x)))
    (ht : wordSwapEnergy w (fun x => f x-G x) (fun x => f x-G x) / 2 ≤
      maskEnergy t w (fun x => f x-G x) (fun x => f x-G x)) :
    let m := agreementMask s t
    (γ^2/8)*wordL2Energy w f/((C+γ^2/4+1)*B^2) ≤
      ∑ z : {i : I // i ∉ m} → S, if isGoodFrozenStep s t w f G r C γ z
        then outsideWeight m w z else 0 := by
  classical
  let E := wordL2Energy w f
  let D (x : I → S) := f x-G x
  let R := wordL2Energy w D
  let q := wordSwapEnergy w D D
  let δ := γ^2/8
  have hw₀ (i x) : 0 ≤ w i x := (hw i x).le
  have hR : 0 < R := (mul_pos hγ hfE).trans_le
    (hbig.trans (sqrt_wordSwapEnergy_le_L2 w D hw₀))
  have hq : γ^2*E^2 ≤ q := by
    have H := pow_le_pow_left₀ (mul_nonneg hγ.le hfE.le) hbig 2
    rw [mul_pow, Real.sq_sqrt (wordSwapEnergy_nonneg w D D hw₀)] at H
    exact H
  obtain ⟨c,a,b,hc,hc₂,hres⟩ := high_mask_quantitative_peel t w D hw hR ht
  let P (x : I → S) := (c:ℂ) * (a (maskWords t x).2 * b (maskWords t x).1)
  let D' (x : I → S) := D x - P x
  have hP : MaskRankLE 1 t P := by
    have hfun : P = fun x => b (maskWords t x).1 * ((c:ℂ) * a (maskWords t x).2) := by
      funext x
      dsimp only [P]
      ring
    rw [hfun]
    exact maskRankLE_one t b (fun y => (c : ℂ) * a y)
  have hdrop : wordL2Energy w D' ≤ R-γ^2*E/2 := by
    have H : γ^2*E/2 ≤ q/(2*R) := by
      apply (le_div_iff₀ (mul_pos (by norm_num) hR)).2
      have hh := mul_le_mul_of_nonneg_left hD (mul_nonneg (sq_nonneg γ) hfE.le)
      dsimp only [E,R,D,q] at hh hq ⊢
      nlinarith
    change wordL2Energy w D' = R-c^2 at hres
    rw [hres]
    linarith [H.trans hc₂]
  let m := agreementMask s t
  let w' : ↥m → S → ℝ := fun i => w i.1
  have hδ : 0 < δ := div_pos (sq_pos_of_pos hγ) (by norm_num)
  let A (z : {i : I // i ∉ m} → S) :=
    (C*√(wordSwapEnergy w f f)-wordL2Energy w D')/E-2*δ ≤
      (C*√(wordSwapEnergy w' (sliceMask m z f) (sliceMask m z f))-
        wordL2Energy w' (sliceMask m z D'))/wordL2Energy w' (sliceMask m z f) ∧
    δ*E/(C+2*δ+wordL2Energy w D'/E) ≤ wordL2Energy w' (sliceMask m z f)
  have hgood (z : {i : I // i ∉ m} → S) (hz : A z) : isGoodFrozenStep s t w f G r C γ z := by
    obtain ⟨hpot,he'⟩ := hz
    let f' := sliceMask m z f
    let Q := sliceMask m z (fun x => G x+P x)
    have hQ : MaskRankLE (r+1) (pullMask m s) Q := maskRankLE_agreement_add s t r 1 z G P hr hP
    obtain ⟨G',hG',hopt,henergy⟩ := optimalMaskRank (pullMask m s) w' f'
      (fun i a => hw i.1 a) (r+1)
    have he0 : 0 ≤ wordL2Energy w D' := wordL2Energy_nonneg w D' hw₀
    have hratio : wordL2Energy w D'/E ≤ 1 := by
      apply (div_le_iff₀ hfE).2
      rw [one_mul]
      change R ≤ E at hD
      linarith [mul_nonneg (sq_nonneg γ) hfE.le]
    have hden : 0 < C+2*δ+wordL2Energy w D'/E := by
      linarith [div_nonneg he0 hfE.le]
    have hden' : C+2*δ+wordL2Energy w D'/E ≤ C+γ^2/4+1 := by
      dsimp only [δ]
      linarith
    have hElower : δ*E/(C+γ^2/4+1) ≤ wordL2Energy w' f' :=
      (div_le_div_of_nonneg_left (mul_nonneg hδ.le hfE.le) hden hden').trans he'
    have hE' : 0 < wordL2Energy w' f' :=
      (div_pos (mul_pos hδ hfE) (hden.trans_le hden')).trans_le hElower
    have hD' : (fun x => f' x-Q x) = sliceMask m z D' := by
      funext x
      dsimp only [f',Q,D',D,sliceMask]
      ring
    have hh := hopt Q hQ
    rw [hD'] at hh
    have hprec :
        (C*√(wordSwapEnergy w' f' f')-wordL2Energy w' (sliceMask m z D'))/wordL2Energy w' f' ≤
          swapResidualPotential w' f' G' C := by
      unfold swapResidualPotential
      exact div_le_div_of_nonneg_right (sub_le_sub_left hh _) hE'.le
    have hp' : (C*√(wordSwapEnergy w f f)-wordL2Energy w D')/E-γ^2/4 ≤
        swapResidualPotential w' f' G' C := by
      have hid : 2*δ = γ^2/4 := by dsimp [δ]; ring
      rw [hid] at hpot
      exact hpot.trans hprec
    refine ⟨G',hG',hElower,?_,henergy⟩
    exact peel_and_restrict_potential_gain hfE hdrop hp'
  have hmass := mask_restriction_potential_mass m w f D' C δ B hw₀ hw₁ hC hδ hB hf hfE
  have he₀ : 0 ≤ wordL2Energy w D' := wordL2Energy_nonneg w D' hw₀
  have hratio : wordL2Energy w D'/E ≤ 1 := by
    apply (div_le_iff₀ hfE).2
    rw [one_mul]
    change R ≤ E at hD
    linarith [mul_nonneg (sq_nonneg γ) hfE.le]
  have hden : 0 < C+2*δ+wordL2Energy w D'/E := by linarith [div_nonneg he₀ hfE.le]
  have hden' : C+2*δ+wordL2Energy w D'/E ≤ C+γ^2/4+1 := by dsimp only [δ]; linarith
  have hbound : δ*E/((C+γ^2/4+1)*B^2) ≤ δ*E/((C+2*δ+wordL2Energy w D'/E)*B^2) :=
    div_le_div_of_nonneg_left (mul_nonneg hδ.le hfE.le) (mul_pos hden (sq_pos_of_pos hB))
      (mul_le_mul_of_nonneg_right hden' (sq_nonneg _))
  apply hbound.trans
  refine hmass.trans ?_
  apply Finset.sum_le_sum
  intro z _
  change (if A z then outsideWeight m w z else 0) ≤
    (if isGoodFrozenStep s t w f G r C γ z then outsideWeight m w z else 0)
  have hm : 0 ≤ outsideWeight m w z := Finset.prod_nonneg fun i _ => hw₀ i.1 _
  by_cases hz : A z
  · simp [hz,hgood z hz]
  · by_cases hg : isGoodFrozenStep s t w f G r C γ z <;> simp [hz,hg,hm]

/-- Joint probability of a successful fresh uniform partition and its
conditional random frozen word. -/
theorem swap_iteration_success_mass {I S : Type} [Fintype I] [Fintype S] [DecidableEq I]
    (s : Finset I) (w : I → S → ℝ) (f G : (I → S) → ℂ) (r : ℕ)
    (C γ B : ℝ) (hw : ∀ i a, 0 < w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (hC : 0 < C) (hγ : 0 < γ) (hB : 0 < B) (hf : ∀ x, ‖f x‖ ≤ B)
    (hfE : 0 < wordL2Energy w f) (hr : MaskRankLE r s G)
    (hD : wordL2Energy w (fun x => f x-G x) ≤ wordL2Energy w f)
    (hbig : γ*wordL2Energy w f ≤ √(wordSwapEnergy w (fun x => f x-G x) (fun x => f x-G x))) :
    (γ^2/2)*((γ^2/8)*wordL2Energy w f/((C+γ^2/4+1)*B^2)) ≤
      ∑ t : Finset I, (Fintype.card (Finset I) : ℝ)⁻¹ *
        ∑ z : {i : I // i ∉ agreementMask s t} → S, if isGoodFrozenStep s t w f G r C γ z
          then outsideWeight (agreementMask s t) w z else 0 := by
  classical
  let p : ℝ := (Fintype.card (Finset I) : ℝ)⁻¹
  let L := (γ^2/8)*wordL2Energy w f/((C+γ^2/4+1)*B^2)
  let D (x : I → S) := f x-G x
  let High (t : Finset I) := wordSwapEnergy w D D / 2 ≤ maskEnergy t w D D
  let Prob (t : Finset I) :=
    ∑ z : {i : I // i ∉ agreementMask s t} → S,
      if isGoodFrozenStep s t w f G r C γ z then outsideWeight (agreementMask s t) w z else 0
  have hp : 0 ≤ p := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hL : 0 ≤ L := by
    have hM : 0 ≤ C+γ^2/4+1 := by linarith [sq_nonneg γ]
    exact div_nonneg (mul_nonneg (div_nonneg (sq_nonneg γ) (by norm_num)) hfE.le)
      (mul_nonneg hM (sq_nonneg B))
  have hzero (t) : 0 ≤ Prob t := Finset.sum_nonneg fun z _ => by
    split
    · exact Finset.prod_nonneg fun i _ => (hw i.1 _).le
    · exact le_rfl
  have hhigh : γ^2/2 ≤ ∑ t, if High t then p else 0 :=
    iteration_high_mask_mass w f D γ hw hγ hfE hD hbig
  change (γ^2/2)*L ≤ ∑ t, p*Prob t
  calc
    _ ≤ (∑ t, if High t then p else 0)*L := mul_le_mul_of_nonneg_right hhigh hL
    _ = ∑ t, (if High t then p else 0)*L := Finset.sum_mul _ _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro t _
      by_cases ht : High t
      · have hl : L ≤ Prob t :=
          frozen_step_success_mass s t w f G r C γ B hw hw₁ hC hγ hB hf hfE hr hD hbig ht
        simp only [ht,ite_true]
        exact mul_le_mul_of_nonneg_left hl hp
      · simp only [ht,ite_false,zero_mul]
        exact mul_nonneg hp (hzero t)

end Green17
