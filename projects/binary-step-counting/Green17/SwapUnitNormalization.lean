module
public import Green17.HalfSwapTerminalScores
public import Green17.MaskSchmidtSplit

/-! Explicit conversion between normalized square-root swap score, a
unit-L² Schmidt instance, and the small terminal residual. -/
public section
open scoped BigOperators
namespace Green17

theorem wordSchmidt_square_sum {I J S K : Type*}
    [Fintype I] [Fintype J] [Fintype S] [DecidableEq I] [DecidableEq J]
    [Fintype K] [DecidableEq K] (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ)
    (a : K → (I → S) → ℂ) (b : K → (J → S) → ℂ) (c : K → ℝ)
    (ha : ∀ i j, finiteWeightedInner (fun x : I → S => ∏ k, w (Sum.inl k) (x k)) (a i) (a j) =
      if i = j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner (fun y : J → S => ∏ k, w (Sum.inr k) (y k)) (b i) (b j) =
      if i = j then 1 else 0)
    (hF : ∀ x y, f (Sum.elim x y) = ∑ i, (c i : ℂ)*(a i x*b i y)) :
    (∑ i, c i^2) = wordL2Energy w f := by
  rw [wordL2Energy_split]
  have H := truncated_schmidt_residual_energy
    (fun x : I → S => ∏ k, w (Sum.inl k) (x k))
    (fun y : J → S => ∏ k, w (Sum.inr k) (y k))
    (fun x y => f (Sum.elim x y)) a b c ha hb hF ∅
  simpa only [schmidtTruncation,Finset.sum_empty,sub_zero,rectL2Energy] using H.symm

theorem normalizedSwap_scale_unit {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i x, 0 ≤ w i x)
    (he : 0 < wordL2Energy w f) :
    let k := (√(wordL2Energy w f))⁻¹
    let F := fun x => (k:ℂ)*f x
    wordL2Energy w F = 1 ∧
    wordSwapEnergy w F F = (HalfSwapState.normalizedSwap w f)^2 := by
  dsimp only
  let E := wordL2Energy w f
  let A := wordSwapEnergy w f f
  let s := √E
  have hs : 0 < s := Real.sqrt_pos.mpr he
  have hs₂ : s^2 = E := Real.sq_sqrt he.le
  have hA : 0 ≤ A := wordSwapEnergy_nonneg w f f hw
  constructor
  · rw [wordL2Energy_scale]
    change s⁻¹^2 * E = 1
    rw [← hs₂,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hs.ne')]
  · rw [wordSwapEnergy_scale]
    unfold HalfSwapState.normalizedSwap
    change s⁻¹^4*A = (√A / E)^2
    rw [div_pow, Real.sq_sqrt hA, ← hs₂, inv_pow, ← pow_mul]
    ring

theorem normalizedSwap_nonneg {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i x, 0 ≤ w i x) :
    0 ≤ HalfSwapState.normalizedSwap w f :=
  div_nonneg (Real.sqrt_nonneg _) (wordL2Energy_nonneg w f hw)

theorem normalizedSwap_unit_le {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i x, 0 ≤ w i x)
    (he : 0 < wordL2Energy w f) : HalfSwapState.normalizedSwap w f ≤ 1 := by
  unfold HalfSwapState.normalizedSwap
  exact (div_le_one he).mpr (sqrt_wordSwapEnergy_le_L2 w f hw)

theorem scaled_terminal_fourthNorm {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (w : I → S → ℝ) (f g : (I → S) → ℂ)
    (hw : ∀ i x, 0 ≤ w i x) (he : 0 < wordL2Energy w f) (γ : ℝ) (hγ : 0 ≤ γ)
    (h : √(wordSwapEnergy w (f-g) (f-g)) ≤ γ*wordL2Energy w f) :
    let k := (√(wordL2Energy w f))⁻¹
    wordSwapFourthNorm w (fun x => (k:ℂ)*f x-(k:ℂ)*g x) ≤ √γ := by
  dsimp only
  let E := wordL2Energy w f
  let k := (√E)⁻¹
  have hk : 0 < k := inv_pos.mpr (Real.sqrt_pos.mpr he)
  have hf : (fun x => (k:ℂ)*f x-(k:ℂ)*g x) = (k:ℂ) • (f-g) := by
    funext x
    change (k:ℂ)*f x-(k:ℂ)*g x = (k:ℂ)*(f x-g x)
    ring
  change wordSwapFourthNorm w (fun x => (k:ℂ)*f x-(k:ℂ)*g x) ≤ _
  rw [hf,wordSwapFourthNorm_smul _ _ _ hw,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
  have hn := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul hγ] at hn
  refine (mul_le_mul_of_nonneg_left hn hk.le).trans_eq ?_
  change (√E)⁻¹ * (√γ * √E) = √γ
  calc
    _ = √γ * ((√E)⁻¹ * √E) := by ring
    _ = _ := by rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr he).ne',mul_one]

end Green17
#print axioms Green17.wordSchmidt_square_sum
#print axioms Green17.normalizedSwap_scale_unit
#print axioms Green17.scaled_terminal_fourthNorm
