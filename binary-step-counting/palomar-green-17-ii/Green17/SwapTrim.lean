module
public import Green17.SwapFourthNorm
public import Green17.ProductSwapFactor

/-! Quantitative control of discarded small singular components. -/
public section
open scoped BigOperators
namespace Green17

@[expose] def splitProductTest {I J S : Type*}
    (a : (I → S) → ℂ) (b : (J → S) → ℂ) (x : (I ⊕ J) → S) : ℂ :=
  a (fun i => x (Sum.inl i)) * b (fun j => x (Sum.inr j))

theorem wordL2Energy_splitProduct {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] (w : I ⊕ J → S → ℝ)
    (a : (I → S) → ℂ) (b : (J → S) → ℂ) :
    wordL2Energy w (splitProductTest a b) =
      wordL2Energy (fun i => w (Sum.inl i)) a * wordL2Energy (fun j => w (Sum.inr j)) b := by
  rw [wordL2Energy_split]
  unfold wordL2Energy
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [splitProductTest,Sum.elim_inl,Sum.elim_inr,norm_mul,mul_pow]
  ring

theorem one_rank_term_fourthNorm_le {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] (w : I ⊕ J → S → ℝ)
    (a : (I → S) → ℂ) (b : (J → S) → ℂ) (c : ℝ)
    (hw : ∀ i s, 0 ≤ w i s) (hc : 0 ≤ c)
    (ha : wordL2Energy (fun i => w (Sum.inl i)) a = 1)
    (hb : wordL2Energy (fun j => w (Sum.inr j)) b = 1) :
    wordSwapFourthNorm w ((c:ℂ) • splitProductTest a b) ≤ c := by
  have h := wordSwapFourthNorm_le_L2 w (splitProductTest a b) hw
  rw [wordL2Energy_splitProduct, ha, hb, mul_one, Real.sqrt_one] at h
  rw [wordSwapFourthNorm_smul _ _ _ hw,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
  exact mul_le_of_le_one_right hc h

/-- A discarded finite subfamily with coefficients at most η raises
the residual seminorm by at most its size times η. -/
theorem trim_small_schmidt_coefficients {I J S K : Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ)
    (a : K → (I → S) → ℂ) (b : K → (J → S) → ℂ) (c : K → ℝ) (T : Finset K) (η : ℝ)
    (hw : ∀ i s, 0 ≤ w i s) (hc : ∀ k ∈ T, 0 ≤ c k) (hη : 0 ≤ η)
    (ha : ∀ k ∈ T, wordL2Energy (fun i => w (Sum.inl i)) (a k) = 1)
    (hb : ∀ k ∈ T, wordL2Energy (fun j => w (Sum.inr j)) (b k) = 1) :
    let big := T.filter (fun k => η < c k)
    let P (k : K) := (c k : ℂ) • splitProductTest (a k) (b k)
    wordSwapFourthNorm w (f-(∑ k ∈ big,P k)) ≤
      wordSwapFourthNorm w (f-(∑ k ∈ T,P k)) + (T.card:ℝ)*η := by
  classical
  dsimp only
  let P (k : K) := (c k : ℂ) • splitProductTest (a k) (b k)
  let U := T.filter (fun k => ¬η < c k)
  let V := T.filter (fun k => η < c k)
  have hpart : (∑ k ∈ V,P k) + (∑ k ∈ U,P k) = ∑ k ∈ T,P k :=
    Finset.sum_filter_add_sum_filter_not T (fun k => η < c k) P
  have hsplit : f-(∑ k ∈ V,P k) =
      (f-(∑ k ∈ T,P k)) + (∑ k ∈ U,P k) := by
    rw [← hpart]
    abel
  have hterms : ∑ k ∈ U, wordSwapFourthNorm w (P k) ≤ (T.card:ℝ)*η := by
    calc
      _ ≤ ∑ k ∈ U, η := by
        apply Finset.sum_le_sum
        intro k hk
        have hkt : k ∈ T := (Finset.mem_filter.mp hk).1
        exact (one_rank_term_fourthNorm_le w _ _ _ hw (hc k hkt) (ha k hkt) (hb k hkt)).trans
          (le_of_not_gt (Finset.mem_filter.mp hk).2)
      _ = (U.card:ℝ)*η := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le T _) hη
  change wordSwapFourthNorm w (f-(∑ k ∈ V,P k)) ≤ _
  rw [hsplit]
  exact (wordSwapFourthNorm_add w _ _ hw).trans
    (add_le_add (le_refl _) ((wordSwapFourthNorm_sum_le w U P hw).trans hterms))

end Green17
