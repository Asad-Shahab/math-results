module
public import Green17.BoxAverage

/-! Identifying a fixed mask swap with the corresponding rectangular box. -/
public section
open scoped BigOperators
namespace Green17

/-- A word decomposes into its restrictions to a mask and its complement. -/
@[expose] def maskWords {I S : Type*} [DecidableEq I] (m : Finset I) :
    (I → S) ≃ (({i : I // i ∈ m} → S) × ({i : I // i ∉ m} → S)) where
  toFun x := (fun i => x i.1, fun i => x i.1)
  invFun ab i := if h : i ∈ m then ab.1 ⟨i,h⟩ else ab.2 ⟨i,h⟩
  left_inv x := by funext i; by_cases h : i ∈ m <;> simp [h]
  right_inv ab := by apply Prod.ext <;> funext i <;> simp [i.2]

theorem maskWords_exchange {I S : Type*} [DecidableEq I] (m : Finset I) (x y : I → S) :
    maskWords m (exchange m x y) = ((maskWords m y).1, (maskWords m x).2) := by
  apply Prod.ext <;> funext i <;> simp [maskWords, exchange, i.2]

theorem maskWords_product_weight {I S : Type*} [Fintype I] [DecidableEq I]
    (m : Finset I) (w : I → S → ℝ) (x : I → S) :
    (∏ i : {i : I // i ∈ m}, w i.1 ((maskWords m x).1 i)) *
      (∏ i : {i : I // i ∉ m}, w i.1 ((maskWords m x).2 i)) = ∏ i, w i (x i) := by
  simp only [maskWords, Equiv.coe_fn_mk]
  convert Fintype.prod_subtype_mul_prod_subtype (· ∈ m) (fun i => w i (x i)) using 2;
    exact Finset.prod_congr (Finset.ext fun i => by simp) (fun i _ => rfl)

/-- Rearranges the two split words into their two coordinate pairs. -/
@[expose] def rectPairEquiv (X Y : Type*) : ((X × Y) × (X × Y)) ≃
    ((X × X) × (Y × Y)) where
  toFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Expanded rectangular box integrand in independent coordinate pairs. -/
theorem rectBox_eq_pairs {X Y : Type*} [Fintype X] [Fintype Y]
    (u : X → ℝ) (v : Y → ℝ) (f₁ f₂ f₃ f₄ : X → Y → ℂ) :
    rectBox u v f₁ f₂ f₃ f₄ =
      ∑ p : (X × X) × (Y × Y),
        ((u p.1.1 * u p.1.2 * v p.2.1 * v p.2.2 : ℝ) : ℂ) *
          (f₁ p.1.1 p.2.1 * f₂ p.1.2 p.2.2 *
            star (f₃ p.1.2 p.2.1 * f₄ p.1.1 p.2.2)) := by
  classical
  have hs (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  rw [Fintype.sum_prod_type]
  unfold rectBox
  apply Finset.sum_congr rfl
  intro p _
  simp only [Fintype.sum_prod_type, rectGram, star_sum, star_mul, star_star, hs,
    Finset.mul_sum, Finset.sum_mul, Complex.ofReal_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro y' _
  ring


/-- Product marginal weight on the mask. -/
@[expose] noncomputable def maskWeight {I S : Type*} [Fintype I] [DecidableEq I]
    (m : Finset I) (w : I → S → ℝ) (x : {i : I // i ∈ m} → S) : ℝ :=
  ∏ i, w i.1 (x i)

/-- Product marginal weight on the complement. -/
@[expose] noncomputable def outsideWeight {I S : Type*} [Fintype I] [DecidableEq I]
    (m : Finset I) (w : I → S → ℝ) (x : {i : I // i ∉ m} → S) : ℝ :=
  ∏ i, w i.1 (x i)

@[expose] def splitFn {I S : Type*} [DecidableEq I] (m : Finset I)
    (f : (I → S) → ℂ) (x : {i : I // i ∈ m} → S) (y : {i : I // i ∉ m} → S) : ℂ :=
  f ((maskWords m).symm (x,y))

/-- Exact fixed-mask version of the probabilistic box/swap identity. -/
theorem fixedMask_eq_rectBox {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f₁ f₂ f₃ f₄ : (I → S) → ℂ) :
    (∑ p : (I → S) × (I → S), (((∏ i, w i (p.1 i)) * (∏ i, w i (p.2 i)) : ℝ) : ℂ) *
      (f₁ p.1 * f₂ p.2 * star (f₃ (exchange m p.1 p.2) * f₄ (exchange m p.2 p.1)))) =
      rectBox (maskWeight m w) (outsideWeight m w)
        (splitFn m f₁) (splitFn m f₂) (splitFn m f₃) (splitFn m f₄) := by
  rw [rectBox_eq_pairs]
  let e := ((maskWords (S := S) m).prodCongr (maskWords (S := S) m)).trans (rectPairEquiv _ _)
  apply Fintype.sum_equiv e
  intro p
  simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply, rectPairEquiv, Equiv.coe_fn_mk, Prod.map_fst, Prod.map_snd]
  have h (x y : I → S) :
      (maskWords m).symm ((maskWords m y).1,(maskWords m x).2) = exchange m x y := by
    rw [← maskWords_exchange, Equiv.symm_apply_apply]
  have hs (x : I → S) : exchange m x x = x := by funext i; simp [exchange]
  simp only [splitFn, Prod.mk.eta, h, hs]
  congr 1
  congr 1
  calc
    _ = (maskWeight m w (maskWords m p.1).1 * outsideWeight m w (maskWords m p.1).2) *
        (maskWeight m w (maskWords m p.2).1 * outsideWeight m w (maskWords m p.2).2) := by
          rw [maskWeight, outsideWeight, maskWords_product_weight,
            maskWeight, outsideWeight, maskWords_product_weight]
    _ = _ := by ring


theorem rectBox_repeated_eq_energy {X Y : Type*} [Fintype X] [Fintype Y]
    (u : X → ℝ) (v : Y → ℝ) (f g : X → Y → ℂ) :
    rectBox u v f g f g =
      (rectEnergy v u (Function.swap f) (Function.swap g) : ℂ) := by
  rw [rectEnergy_cast_eq_column, rectBox, Fintype.sum_prod_type]

/-- The nonnegative self-pair contribution of a single fixed mask. -/
@[expose] noncomputable def maskEnergy {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f g : (I → S) → ℂ) : ℝ :=
  rectEnergy (outsideWeight m w) (maskWeight m w)
    (Function.swap (splitFn m f)) (Function.swap (splitFn m g))

theorem maskEnergy_nonneg {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f g : (I → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) :
    0 ≤ maskEnergy m w f g :=
  rectEnergy_nonneg _ _ _ _ fun _ => Finset.prod_nonneg fun i _ => hw i.1 _

theorem maskEnergy_mixed_sq_le {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f g : (I → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) :
    maskEnergy m w f g ^ 2 ≤ maskEnergy m w f f * maskEnergy m w g g :=
  rectEnergy_mixed_sq_le _ _ _ _
    (fun _ => Finset.prod_nonneg fun i _ => hw i.1 _)
    (fun _ => Finset.prod_nonneg fun i _ => hw i.1 _)

theorem fixedMask_repeated_eq_energy {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f g : (I → S) → ℂ) :
    (∑ p : (I → S) × (I → S), (((∏ i, w i (p.1 i)) * (∏ i, w i (p.2 i)) : ℝ) : ℂ) *
      (f p.1 * g p.2 * star (f (exchange m p.1 p.2) * g (exchange m p.2 p.1)))) =
      (maskEnergy m w f g : ℂ) := by
  rw [fixedMask_eq_rectBox, rectBox_repeated_eq_energy, maskEnergy]

/-- Mixed-to-pure finite swap estimate, over a weighted family of masks. -/
theorem maskEnergy_average_mixed_sq_le {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (M : Finset (Finset I)) (a : Finset I → ℝ)
    (w : I → S → ℝ) (f g : (I → S) → ℂ) (ha : ∀ m ∈ M, 0 ≤ a m)
    (hw : ∀ i x, 0 ≤ w i x) :
    (∑ m ∈ M, a m * maskEnergy m w f g) ^ 2 ≤
      (∑ m ∈ M, a m * maskEnergy m w f f) *
      (∑ m ∈ M, a m * maskEnergy m w g g) :=
  sum_sq_le_sum_mul_sum_of_pointwise M a _ _ _ ha
    (fun m _ => maskEnergy_nonneg m w f g hw)
    (fun m _ => maskEnergy_nonneg m w f f hw)
    (fun m _ => maskEnergy_nonneg m w g g hw)
    (fun m _ => maskEnergy_mixed_sq_le m w f g hw)


/-- The real swap energy uses independent product-law words and a uniform mask. -/
@[expose] noncomputable def wordSwapEnergy {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f g : (I → S) → ℂ) : ℝ :=
  (∑ m : Finset I, maskEnergy m w f g) / (Fintype.card (Finset I) : ℝ)

theorem swapRank_gram_eq_energy {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f g : (I → S) → ℂ) :
    (∑ p : (I → S) × (I → S),
      (((∏ i, w i (p.1 i)) * (∏ i, w i (p.2 i)) : ℝ) : ℂ) *
        (f p.1 * g p.2 * star (swapAverage (fun q => f q.1 * g q.2) p))) =
      (wordSwapEnergy w f g : ℂ) := by
  let W (p : (I → S) × (I → S)) : ℂ :=
    ((∏ i, w i (p.1 i)) * (∏ i, w i (p.2 i)) : ℝ)
  let N : ℂ := Fintype.card (Finset I)
  let K (p : (I → S) × (I → S)) (m : Finset I) :=
    W p * (f p.1 * g p.2 * star (f (exchange m p.1 p.2) * g (exchange m p.2 p.1)))
  calc
    _ = (∑ p, ∑ m, K p m) / N := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      simp only [swapAverage, star_div₀, star_natCast, star_sum, exchangePair, W, N, K,
        ← Finset.mul_sum]
      ring
    _ = (∑ m : Finset I, (maskEnergy m w f g : ℂ)) / N := by
      rw [Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun m _ => fixedMask_repeated_eq_energy m w f g
    _ = _ := by
      simp only [wordSwapEnergy, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast, N]

/-- BKLM VI Lemma 3.5(3) for arbitrary finite independent coordinate laws. -/
theorem wordSwapEnergy_mixed_sq_le {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f g : (I → S) → ℂ) (hw : ∀ i x, 0 ≤ w i x) :
    wordSwapEnergy w f g ^ 2 ≤ wordSwapEnergy w f f * wordSwapEnergy w g g := by
  have h := maskEnergy_average_mixed_sq_le Finset.univ (fun _ => 1) w f g
    (fun _ _ => zero_le_one) hw
  simp only [one_mul] at h
  unfold wordSwapEnergy
  rw [div_pow, div_mul_div_comm, ← pow_two (Fintype.card (Finset I) : ℝ)]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)


/-- The real swap energy agrees with the weighted squared Gram average. -/
theorem wordSwapEnergy_eq_gram_sq {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f g : (I → S) → ℂ) :
    wordSwapEnergy w f g =
      ∑ p : (I → S) × (I → S),
        ((∏ i, w i (p.1 i)) * (∏ i, w i (p.2 i))) *
          ‖swapAverage (fun q => f q.1 * g q.2) p‖ ^ 2 := by
  let W (p : (I → S) × (I → S)) := (∏ i, w i (p.1 i)) * (∏ i, w i (p.2 i))
  let F (p : (I → S) × (I → S)) := f p.1 * g p.2
  have hw (m : Finset I) (p : (I → S) × (I → S)) : W (exchangePair m p) = W p := by
    simp only [W, ← Finset.prod_mul_distrib]
    exact prod_pair_weight_exchange_invariant w m p
  apply Complex.ofReal_injective
  rw [← swapRank_gram_eq_energy]
  change (∑ p, (W p : ℂ) * (F p * star (swapAverage F p))) =
    ((∑ p, W p * ‖swapAverage F p‖ ^ 2 : ℝ) : ℂ)
  rw [swap_inner_eq_gram W F F hw]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
  ring

end Green17
