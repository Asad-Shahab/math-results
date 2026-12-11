module
public import Green17.MaskRestrictionPotential
public import Green17.PotentialPeelArithmetic

/-! One deterministic successful branch of the swap inverse iteration. -/
public section
open scoped BigOperators
namespace Green17

@[expose] noncomputable def swapResidualPotential {I S : Type*} [Fintype I] [Fintype S]
    [DecidableEq I] (w : I → S → ℝ) (f G : (I → S) → ℂ) (C : ℝ) : ℝ :=
  (C * √(wordSwapEnergy w f f) - wordL2Energy w (fun x => f x-G x)) / wordL2Energy w f

theorem mask_restriction_select {I S : Type} [Fintype I] [Fintype S] [DecidableEq I]
    (m : Finset I) (w : I → S → ℝ) (f g : (I → S) → ℂ) (C δ B : ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (hC : 0 < C) (hδ : 0 < δ) (hB : 0 < B) (hf : ∀ x, ‖f x‖ ≤ B)
    (hfE : 0 < wordL2Energy w f) :
    let v : ↥m → S → ℝ := fun i => w i.1
    let E := wordL2Energy w f
    let G := wordL2Energy w g
    let e (z : {i : I // i ∉ m} → S) := wordL2Energy v (sliceMask m z f)
    let d (z : {i : I // i ∉ m} → S) := wordL2Energy v (sliceMask m z g)
    let s (z : {i : I // i ∉ m} → S) :=
      √(wordSwapEnergy v (sliceMask m z f) (sliceMask m z f))
    ∃ z, 0 < outsideWeight m w z ∧
      (C*√(wordSwapEnergy w f f)-G)/E-2*δ ≤ (C*s z-d z)/e z ∧
      δ*E/(C+2*δ+G/E) ≤ e z := by
  classical
  dsimp only
  let H := C + 2*δ + wordL2Energy w g / wordL2Energy w f
  have hH : 0 < H := by
    have hn := div_nonneg (wordL2Energy_nonneg w g hw) hfE.le
    dsimp only [H]
    linarith
  let Q (z : {i : I // i ∉ m} → S) :=
    (C*√(wordSwapEnergy w f f)-wordL2Energy w g)/wordL2Energy w f-2*δ ≤
      (C*√(wordSwapEnergy (fun i => w i.1) (sliceMask m z f) (sliceMask m z f))-
        wordL2Energy (fun i => w i.1) (sliceMask m z g)) /
        wordL2Energy (fun i => w i.1) (sliceMask m z f) ∧
    δ*wordL2Energy w f/H ≤ wordL2Energy (fun i => w i.1) (sliceMask m z f)
  change ∃ z, 0 < outsideWeight m w z ∧ Q z
  have hmass := mask_restriction_potential_mass m w f g C δ B hw hw₁ hC hδ hB hf hfE
  have hpos : 0 < δ*wordL2Energy w f/(H*B^2) :=
    div_pos (mul_pos hδ hfE) (mul_pos hH (sq_pos_of_pos hB))
  by_contra hn
  have hz (z : {i : I // i ∉ m} → S) : (if Q z then outsideWeight m w z else 0) ≤ 0 := by
    by_cases h : Q z
    · simpa [h] using le_of_not_gt (fun hp : 0 < outsideWeight m w z => hn ⟨z,hp,h⟩)
    · simp [h]
  have hnon := Finset.sum_nonpos (s := Finset.univ) (fun z _ => hz z)
  exact (not_le_of_gt hpos) (hmass.trans hnon)

/-- Re-truncate after a high-box peel and an agreement restriction. This gives
an explicit successful branch with a positive frozen-word probability. -/
theorem swap_iteration_success_branch {I S : Type} [Fintype I] [Fintype S] [DecidableEq I]
    (s t : Finset I) (w : I → S → ℝ) (f G : (I → S) → ℂ) (r : ℕ)
    (C γ B : ℝ) (hw : ∀ i a, 0 < w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (hC : 0 < C) (hγ : 0 < γ) (hB : 0 < B) (hf : ∀ x, ‖f x‖ ≤ B)
    (hfE : 0 < wordL2Energy w f) (hr : MaskRankLE r s G)
    (hD : wordL2Energy w (fun x => f x-G x) ≤ wordL2Energy w f)
    (hbig : γ*wordL2Energy w f ≤ √(wordSwapEnergy w (fun x => f x-G x) (fun x => f x-G x)))
    (ht : wordSwapEnergy w (fun x => f x-G x) (fun x => f x-G x) / 2 ≤
      maskEnergy t w (fun x => f x-G x) (fun x => f x-G x)) :
    let m := agreementMask s t
    let w' : ↥m → S → ℝ := fun i => w i.1
    ∃ (z : {i : I // i ∉ m} → S) (G' : (↥m → S) → ℂ),
      0 < outsideWeight m w z ∧ MaskRankLE (r+1) (pullMask m s) G' ∧
      (γ^2/8)*wordL2Energy w f/(C+γ^2/4+1) ≤ wordL2Energy w' (sliceMask m z f) ∧
      swapResidualPotential w f G C + γ^2/4 ≤
        swapResidualPotential w' (sliceMask m z f) G' C ∧
      wordL2Energy w' (fun x => sliceMask m z f x - G' x) ≤ wordL2Energy w' (sliceMask m z f) := by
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
  obtain ⟨z,hz,hpot,he'⟩ := mask_restriction_select m w f D' C δ B hw₀ hw₁ hC hδ hB hf hfE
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
  refine ⟨z,G',hz,hG',hElower,?_,henergy⟩
  exact peel_and_restrict_potential_gain hfE hdrop hp'


/-- The high-box event in a successful iteration has probability at least
γ²/2 when the residual energy is at most the original energy. -/
theorem iteration_high_mask_mass {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I]
    (w : I → S → ℝ) (f D : (I → S) → ℂ) (γ : ℝ)
    (hw : ∀ i a, 0 < w i a) (hγ : 0 < γ) (hE : 0 < wordL2Energy w f)
    (hD : wordL2Energy w D ≤ wordL2Energy w f)
    (hbig : γ*wordL2Energy w f ≤ √(wordSwapEnergy w D D)) :
    γ^2/2 ≤ ∑ t : Finset I, if wordSwapEnergy w D D/2 ≤ maskEnergy t w D D
      then (Fintype.card (Finset I) : ℝ)⁻¹ else 0 := by
  have hw₀ (i x) : 0 ≤ w i x := (hw i x).le
  have hDpos : 0 < wordL2Energy w D :=
    (mul_pos hγ hE).trans_le (hbig.trans (sqrt_wordSwapEnergy_le_L2 w D hw₀))
  have hq := pow_le_pow_left₀ (mul_nonneg hγ.le hE.le) hbig 2
  rw [mul_pow, Real.sq_sqrt (wordSwapEnergy_nonneg w D D hw₀)] at hq
  have H : γ^2/2 ≤ wordSwapEnergy w D D/(2*wordL2Energy w D^2) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hDpos))).2
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hDpos.le hD 2) (sq_nonneg γ)
    nlinarith
  exact H.trans (high_mask_mass w D hw hDpos)

theorem iteration_high_mask_exists {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I]
    (w : I → S → ℝ) (f D : (I → S) → ℂ) (γ : ℝ)
    (hw : ∀ i a, 0 < w i a) (hγ : 0 < γ) (hE : 0 < wordL2Energy w f)
    (hD : wordL2Energy w D ≤ wordL2Energy w f)
    (hbig : γ*wordL2Energy w f ≤ √(wordSwapEnergy w D D)) :
    ∃ t : Finset I, wordSwapEnergy w D D/2 ≤ maskEnergy t w D D := by
  by_contra hn
  push Not at hn
  have H := iteration_high_mask_mass w f D γ hw hγ hE hD hbig
  simp [not_le.mpr (hn _)] at H
  exact (not_le_of_gt (div_pos (sq_pos_of_pos hγ) (by norm_num))) H

end Green17
