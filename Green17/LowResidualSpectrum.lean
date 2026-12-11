module
public import Green17.DominantSchmidtGain

/-! Reduction from a low swap residual to the two exact spectral alternatives. -/
public section
open scoped BigOperators
namespace Green17

theorem approx_swap_lower {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I]
    (w : I → S → ℝ) (f F : (I → S) → ℂ) (δ : ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (_hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hsmall : wordSwapFourthNorm w (f-F) ≤ (δ/48)*wordSwapFourthNorm w f) :
    (1-δ/12)*wordSwapEnergy w f f ≤ wordSwapEnergy w F F := by
  let t := δ/48
  let n := wordSwapFourthNorm w f
  have ht : 0 ≤ 1-t := by dsimp [t]; linarith
  have h := wordSwapFourthNorm_sub_lower w f F hw
  have hN : (1-t)*n ≤ wordSwapFourthNorm w F := by
    change n - wordSwapFourthNorm w (f-F) ≤ _ at h
    change wordSwapFourthNorm w (f-F) ≤ t*n at hsmall
    nlinarith
  have hh := pow_le_pow_left₀ (mul_nonneg ht (wordSwapFourthNorm_nonneg w f)) hN 4
  change ((1-t)*wordSwapFourthNorm w f)^4 ≤ _ at hh
  rw [mul_pow, wordSwapFourthNorm_pow_four _ _ hw, wordSwapFourthNorm_pow_four _ _ hw] at hh
  have h4 : 1-δ/12 ≤ (1-t)^4 := by
    have hpos : 0 ≤ t^2*((t-2)^2+2) := mul_nonneg (sq_nonneg t) (by positivity)
    have hid : (1-t)^4-(1-4*t) = t^2*((t-2)^2+2) := by ring
    have ht' : 4*t = δ/12 := by dsimp [t]; ring
    nlinarith
  exact (mul_le_mul_of_nonneg_right h4 (wordSwapEnergy_nonneg w f f hw)).trans hh

@[expose] noncomputable def spectralDiagonal {K : Type*} [Fintype K]
    (p : K → ℝ) (A : K → K → ℝ) : ℝ :=
  ∑ i, p i^2*A i i

@[expose] noncomputable def spectralOffDiagonal {K : Type*} [Fintype K] [DecidableEq K]
    (p : K → ℝ) (A : K → K → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else p i*p j*A i j

theorem spectral_sum_split {K : Type*} [Fintype K] [DecidableEq K]
    (p : K → ℝ) (A : K → K → ℝ) :
    (∑ i, ∑ j, p i*p j*A i j) = spectralDiagonal p A+spectralOffDiagonal p A := by
  unfold spectralDiagonal spectralOffDiagonal
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ j, ((if i = j then p i^2*A i i else 0) +
          (if i = j then 0 else p i*p j*A i j)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i = j
      · subst j
        simp [pow_two]
      · simp [h]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp

/-- Exact low-residual alternatives, before sampling the finite phases:
either a nonnegligible diagonal improves, or the doubled mixed score does. -/
theorem low_residual_spectral_alternatives {K : Type*} [Fintype K] [DecidableEq K]
    (p : K → ℝ) (A : K → K → ℝ) (q δ : ℝ)
    (hq : 0 < q) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1-δ) (hp₁ : ∑ i, p i ≤ 1)
    (hA : ∀ i, 0 ≤ A i i ∧ A i i ≤ 1)
    (ht : (1-δ/12)*q ≤ ∑ i, ∑ j, p i*p j*A i j) :
    (∃ i, δ*q/10 < p i ∧ (1+δ/2)*q ≤ A i i) ∨
      (1+δ/6)*q ≤ spectralDiagonal p A+2*spectralOffDiagonal p A := by
  rw [spectral_sum_split] at ht
  by_cases h : spectralOffDiagonal p A ≤ δ*q/4
  · left
    exact small_off_diagonal_select p (fun i => A i i) q δ hq hδ hδ₁ hp hp₁ hA
      (low_residual_diagonal_bound h ht)
  · right
    exact low_residual_phase_bound (le_of_lt (lt_of_not_ge h)) ht


/-- Actual split-word one-sided spectrum enters the low-residual dichotomy. -/
theorem low_residual_word_spectrum {I J S K : Type*}
    [Fintype I] [Fintype J] [Fintype S] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (w : I ⊕ J → S → ℝ) (f F : (I ⊕ J → S) → ℂ)
    (a : K → (I → S) → ℂ) (b : K → (J → S) → ℂ) (c : K → ℝ) (δ : ℝ)
    (hw : ∀ i x, 0 ≤ w i x)
    (ha : ∀ i j, finiteWeightedInner (fun x : I → S => ∏ k, w (Sum.inl k) (x k)) (a i) (a j) =
      if i = j then 1 else 0)
    (hb : ∀ j, wordL2Energy (fun i => w (Sum.inr i)) (b j) = 1)
    (hF : ∀ x, F x = ∑ k, (c k : ℂ) * a k (fun i => x (Sum.inl i)) * b k (fun j => x (Sum.inr j)))
    (hd : 0 < δ) (hd₁ : δ ≤ 1) (hq : 0 < wordSwapEnergy w f f)
    (hc : ∀ j, c j^2 ≤ 1-δ) (hc₁ : ∑ j, c j^2 ≤ 1)
    (hsmall : wordSwapFourthNorm w (f-F) ≤ (δ/48)*wordSwapFourthNorm w f) :
    let p (i : K) := c i^2
    let E (i j : K) := wordSwapEnergy (fun t => w (Sum.inr t)) (b i) (b j)
    let q := wordSwapEnergy w f f
    (∃ i, δ*q/10 < p i ∧ (1+δ/2)*q ≤ E i i) ∨
      (1+δ/6)*q ≤ spectralDiagonal p E+2*spectralOffDiagonal p E := by
  dsimp only
  let w' (j : J) := w (Sum.inr j)
  have h0 (j x) : 0 ≤ w' j x := hw (Sum.inr j) x
  have hl (j : K) : 0 ≤ wordSwapEnergy w' (b j) (b j) ∧ wordSwapEnergy w' (b j) (b j) ≤ 1 := by
    refine ⟨wordSwapEnergy_nonneg _ _ _ h0,?_⟩
    have H := wordSwapEnergy_le_norm_products w' (b j) (b j) h0
    change wordSwapEnergy w' (b j) (b j) ≤ wordL2Energy w' (b j)*wordL2Energy w' (b j) at H
    have hnorm : wordL2Energy w' (b j) = 1 := hb j
    simpa only [hnorm,mul_one] using H
  apply low_residual_spectral_alternatives (fun i => c i^2)
    (fun i j => wordSwapEnergy w' (b i) (b j)) (wordSwapEnergy w f f) δ hq hd hd₁
    (fun j => ⟨sq_nonneg _,hc j⟩) hc₁ hl
  exact (approx_swap_lower w f F δ hw hd.le hd₁ hsmall).trans
    (wordSwapEnergy_le_one_sided_schmidt w F a b c hw ha hF)

end Green17
