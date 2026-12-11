module
public import Green17.SwapTrim
public import Green17.LowResidualArithmetic

/-! The dominant-product branch of the low-residual swap inverse. -/
public section
namespace Green17

theorem wordSwapFourthNorm_sub_lower {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I]
    (w : I → S → ℝ) (f g : (I → S) → ℂ) (hw : ∀ i a, 0 ≤ w i a) :
    wordSwapFourthNorm w f - wordSwapFourthNorm w (f-g) ≤ wordSwapFourthNorm w g := by
  have h := wordSwapFourthNorm_add w g (f-g) hw
  have H : g+(f-g) = f := by abel
  rw [H] at h
  linarith

/-- A rank-one component whose residual energy is tiny relative to the
swap root forces one factor to improve the pure score. -/
theorem dominant_rank_component_swap_gain {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ)
    (a : (I → S) → ℂ) (b : (J → S) → ℂ) (c : ℝ) (hw : ∀ i x, 0 ≤ w i x)
    (hc : c^2 ≤ 1) (hq : 0 < wordSwapEnergy w f f) (hq₁ : wordSwapEnergy w f f ≤ 981/1000)
    (herr : wordL2Energy w (f-(c:ℂ) • splitProductTest a b) ≤ (wordSwapFourthNorm w f/1000)^2) :
    (1001:ℝ)/1000*wordSwapEnergy w f f ≤ wordSwapEnergy (fun i => w (Sum.inl i)) a a ∨
      (1001:ℝ)/1000*wordSwapEnergy w f f ≤ wordSwapEnergy (fun j => w (Sum.inr j)) b b := by
  let F := (c:ℂ) • splitProductTest a b
  let q := wordSwapEnergy w f f
  let A := wordSwapEnergy (fun i => w (Sum.inl i)) a a
  let B := wordSwapEnergy (fun j => w (Sum.inr j)) b b
  let n := wordSwapFourthNorm w f
  have hn : 0 ≤ n := wordSwapFourthNorm_nonneg _ _
  have hroot : wordSwapFourthNorm w (f-F) ≤ n/1000 := by
    refine (wordSwapFourthNorm_le_L2 w (f-F) hw).trans ?_
    exact Real.sqrt_le_iff.mpr ⟨div_nonneg hn (by norm_num),herr⟩
  have hterm : (999:ℝ)/1000*n ≤ wordSwapFourthNorm w F := by
    have h := wordSwapFourthNorm_sub_lower w f F hw
    change n - wordSwapFourthNorm w (f-F) ≤ _ at h
    linarith
  have hterm4 := pow_le_pow_left₀ (mul_nonneg (by norm_num : 0 ≤ (999:ℝ)/1000) hn) hterm 4
  rw [wordSwapFourthNorm_pow_four _ _ hw,mul_pow,wordSwapFourthNorm_pow_four _ _ hw] at hterm4
  have hF : wordSwapEnergy w F F = c^4*(A*B) := by
    have hfun : F = fun x => (c:ℂ) * splitProductTest a b x := rfl
    rw [hfun,wordSwapEnergy_scale]
    congr 1
    exact wordSwapEnergy_tensor_word w a b
  rw [hF] at hterm4
  have hA : 0 ≤ A := wordSwapEnergy_nonneg _ _ _ (fun i x => hw (Sum.inl i) x)
  have hB : 0 ≤ B := wordSwapEnergy_nonneg _ _ _ (fun j x => hw (Sum.inr j) x)
  have hc₄ : c^4 ≤ 1 := by
    have h := pow_le_pow_left₀ (sq_nonneg c) hc 2
    simpa only [← pow_mul,one_pow] using h
  have hmain : (99:ℝ)/100*q ≤ A*B := by
    calc
      _ ≤ ((999:ℝ)/1000)^4*q := mul_le_mul_of_nonneg_right (by norm_num) hq.le
      _ ≤ c^4*(A*B) := hterm4
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc₄ (mul_nonneg hA hB)
  exact dominant_product_gain hq hq₁ hA hB hmain

end Green17
