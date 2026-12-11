module
public import Green17.SwapProjection

/-! Orthogonal pairs have at most half their normalized energy in the
swap-invariant space. This sharpens the bound used in BKLM VI §4. -/
public section
open scoped BigOperators
namespace Green17

@[expose] noncomputable def finiteWeightedInner {A : Type*} [Fintype A]
    (w : A → ℝ) (f g : A → ℂ) : ℂ :=
  ∑ a, (w a : ℂ) * (f a * star (g a))

theorem finiteWeightedInner_self {A : Type*} [Fintype A]
    (w : A → ℝ) (f : A → ℂ) :
    finiteWeightedInner w f f = ((∑ a, w a * ‖f a‖ ^ 2 : ℝ) : ℂ) := by
  unfold finiteWeightedInner
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
  ring

theorem finiteWeightedInner_prod {A : Type*} [Fintype A]
    (w : A → ℝ) (f₁ f₂ g₁ g₂ : A → ℂ) :
    finiteWeightedInner (fun p : A × A => w p.1 * w p.2)
      (fun p => f₁ p.1 * f₂ p.2) (fun p => g₁ p.1 * g₂ p.2) =
      finiteWeightedInner w f₁ g₁ * finiteWeightedInner w f₂ g₂ := by
  unfold finiteWeightedInner
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [Complex.ofReal_mul, star_mul]
  ring

/-- The symmetric half-sum of two swapped orthogonal unit products has
squared norm exactly one half. -/
theorem pair_half_symmetrized_norm_sq {A : Type*} [Fintype A]
    (w : A → ℝ) (f g : A → ℂ)
    (hf : ∑ a, w a * ‖f a‖ ^ 2 = 1)
    (hg : ∑ a, w a * ‖g a‖ ^ 2 = 1)
    (hfg : finiteWeightedInner w f g = 0) :
    (∑ p : A × A, (w p.1 * w p.2) * ‖(f p.1 * g p.2 + g p.1 * f p.2) / 2‖ ^ 2) = 1/2 := by
  let W (p : A × A) := w p.1 * w p.2
  let F (p : A × A) := f p.1 * g p.2
  let G (p : A × A) := g p.1 * f p.2
  have hFF : finiteWeightedInner W F F = 1 := by
    rw [finiteWeightedInner_prod, finiteWeightedInner_self, finiteWeightedInner_self, hf, hg]
    norm_num
  have hGG : finiteWeightedInner W G G = 1 := by
    rw [finiteWeightedInner_prod, finiteWeightedInner_self, finiteWeightedInner_self, hf, hg]
    norm_num
  have hFG : finiteWeightedInner W F G = 0 := by
    rw [finiteWeightedInner_prod, hfg, zero_mul]
  have hGF : finiteWeightedInner W G F = 0 := by
    rw [finiteWeightedInner_prod, hfg, mul_zero]
  apply Complex.ofReal_injective
  change ((∑ p, W p * ‖(F p + G p) / 2‖ ^ 2 : ℝ) : ℂ) = _
  rw [← finiteWeightedInner_self]
  calc
    _ = (finiteWeightedInner W F F + finiteWeightedInner W F G +
        (finiteWeightedInner W G F + finiteWeightedInner W G G)) / 4 := by
      unfold finiteWeightedInner
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      simp only [star_div₀, star_add, show star (2 : ℂ) = 2 by norm_num]
      ring
    _ = _ := by norm_num [hFF,hFG,hGF,hGG]

/-- Orthogonal unit tests have mixed swap energy at most one half. -/
theorem wordSwapEnergy_orthogonal_le_half {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f g : (I → S) → ℂ) (hw : ∀ i a, 0 ≤ w i a)
    (hf : ∑ x : I → S, (∏ i, w i (x i)) * ‖f x‖ ^ 2 = 1)
    (hg : ∑ x : I → S, (∏ i, w i (x i)) * ‖g x‖ ^ 2 = 1)
    (hfg : finiteWeightedInner (fun x : I → S => ∏ i, w i (x i)) f g = 0) :
    wordSwapEnergy w f g ≤ 1/2 := by
  let F (p : (I → S) × (I → S)) := f p.1 * g p.2
  let H (p : (I → S) × (I → S)) := (F p + F p.swap) / 2
  have h₀ (p : (I → S) × (I → S)) : 0 ≤ coordinatePairMass w p :=
    mul_nonneg (Finset.prod_nonneg fun i _ => hw i _) (Finset.prod_nonneg fun i _ => hw i _)
  have h := swapAverage_contracts_sq (coordinatePairMass w) H (coordinatePairMass_exchange w) h₀
  have hswap (p) : swapAverage H p = swapAverage F p := swapAverage_half_symmetrize F p
  simp_rw [hswap] at h
  rw [wordSwapEnergy_eq_gram_sq]
  change (∑ p, coordinatePairMass w p * ‖swapAverage F p‖ ^ 2) ≤ _
  have hs (p : (I → S) × (I → S)) :
      H p = (f p.1 * g p.2 + g p.1 * f p.2) / 2 := by
    simp only [H, F, Prod.fst_swap, Prod.snd_swap]
    ring
  simp_rw [hs, coordinatePairMass] at h
  exact h.trans_eq (pair_half_symmetrized_norm_sq (fun x : I → S => ∏ i, w i (x i)) f g hf hg hfg)


/-- The general finite swap contraction upper bound in independent product law. -/
theorem wordSwapEnergy_le_norm_products {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f g : (I → S) → ℂ) (hw : ∀ i a, 0 ≤ w i a) :
    wordSwapEnergy w f g ≤
      (∑ x : I → S, (∏ i, w i (x i)) * ‖f x‖ ^ 2) *
      (∑ y : I → S, (∏ i, w i (y i)) * ‖g y‖ ^ 2) := by
  rw [wordSwapEnergy_eq_gram_sq]
  let F (p : (I → S) × (I → S)) := f p.1 * g p.2
  have h := swapAverage_contracts_sq (coordinatePairMass w) F (coordinatePairMass_exchange w)
    (fun p => mul_nonneg (Finset.prod_nonneg fun i _ => hw i _) (Finset.prod_nonneg fun i _ => hw i _))
  change (∑ p, coordinatePairMass w p * ‖swapAverage F p‖ ^ 2) ≤ _
  refine h.trans_eq ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [coordinatePairMass, F, norm_mul, mul_pow]
  ring

end Green17
