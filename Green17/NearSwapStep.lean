module
public import Green17.SchmidtSwapSelect
public import Green17.WeightedSchmidt

/-! The leading high-swap factor exists by the actual weighted Schmidt theorem. -/
public section
open scoped BigOperators
namespace Green17

@[expose] noncomputable def wordL2Energy {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) : ℝ :=
  ∑ x : I → S, (∏ i, w i (x i)) * ‖f x‖ ^ 2

theorem wordL2Energy_split {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ) :
    wordL2Energy w f =
      ∑ x : I → S, ∑ y : J → S,
        (∏ i, w (Sum.inl i) (x i)) * (∏ j, w (Sum.inr j) (y j)) *
          ‖f (Sum.elim x y)‖ ^ 2 := by
  unfold wordL2Energy
  rw [← Fintype.sum_prod_type (fun p : (I → S) × (J → S) =>
      (∏ i, w (Sum.inl i) (p.1 i)) * (∏ j, w (Sum.inr j) (p.2 j)) * ‖f (Sum.elim p.1 p.2)‖ ^ 2)]
  apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow I J S)
  intro z
  have hs : Sum.elim (fun i => z (Sum.inl i)) (fun j => z (Sum.inr j)) = z := by
    funext i
    cases i <;> rfl
  rw [Fintype.prod_sum_type]
  have hs' : Sum.elim ((Equiv.sumArrowEquivProdArrow I J S z).1)
      ((Equiv.sumArrowEquivProdArrow I J S z).2) = z := hs
  rw [hs']
  rfl

/-- An actual unit array of near-maximal swap admits a normalized Schmidt
factor on the remaining block with a quantitative higher swap score. -/
theorem high_swap_leading_factor {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] [Subsingleton I]
    (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ) (hw : ∀ i x, 0 < w i x)
    (hn : wordL2Energy w f = 1) (hnear : (19:ℝ)/20 ≤ wordSwapEnergy w f f) :
    ∃ c : ℝ, ∃ b : (J → S) → ℂ,
      0 < c ∧ wordL2Energy (fun j => w (Sum.inr j)) b = 1 ∧
      1 - 2*(1-wordSwapEnergy w f f) ≤ c^2 ∧ c^2 ≤ 1 ∧
      wordSwapEnergy w f f + (1-c^2)/2 ≤
        wordSwapEnergy (fun j => w (Sum.inr j)) b b := by
  classical
  let u (x : I → S) := ∏ i, w (Sum.inl i) (x i)
  let v (y : J → S) := ∏ j, w (Sum.inr j) (y j)
  let F (x : I → S) (y : J → S) := f (Sum.elim x y)
  obtain ⟨eig,c,a,b,hc,ha,hb,hF,hcsq⟩ :=
    weightedSchmidt u v (fun x => Finset.prod_pos fun i _ => hw _ _)
      (fun y => Finset.prod_pos fun j _ => hw _ _) F
  have hf (z : I ⊕ J → S) : f z =
      ∑ k, (c k : ℂ) * a k (fun i => z (Sum.inl i)) * b k (fun j => z (Sum.inr j)) := by
    have hz : Sum.elim (fun i => z (Sum.inl i)) (fun j => z (Sum.inr j)) = z := by
      funext i
      cases i <;> rfl
    have H := hF (fun i => z (Sum.inl i)) (fun j => z (Sum.inr j))
    simpa only [F, hz, mul_assoc] using H
  have hr : ∑ k, c k ^ 2 = 1 := by
    rw [wordL2Energy_split] at hn
    exact hcsq.trans hn
  have hA (i j : {k : (I → S) // 0 < eig k}) :
      finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0 := by
    by_cases he : i = j <;> simpa [he] using ha i j
  have hB (i j : {k : (I → S) // 0 < eig k}) :
      finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0 := by
    by_cases he : i = j <;> simpa [he] using hb i j
  have hsel := schmidt_select_for_near_unit_swap w f a b c
    (fun i x => (hw i x).le) hA hB hf hr hnear
  obtain ⟨j,hj,hj',hg⟩ := hsel
  refine ⟨c j,b j,hc j,?_,hj,hj',hg⟩
  have H := hb j j
  simp only [ite_true, finiteWeightedInner_self] at H
  exact_mod_cast H


/-- The scalar estimate surviving the induction when the retained overlap
improves by twice the gain in swap. -/
theorem near_swap_overlap_induction_step {ε c m : ℝ}
    (hε : ε ≤ 1/20) (hc : 0 ≤ c) (hc₁ : c^2 ≤ 1)
    (hc₂ : 1-2*ε ≤ c^2) (hm : 1-2*ε+(1-c^2) ≤ m) :
    1-2*ε ≤ c*m := by
  let δ := 1-c^2
  have hδ : 0 ≤ δ := by dsimp [δ]; linarith
  have hδ' : δ ≤ 2*ε := by dsimp [δ]; linarith
  have ha : 0 ≤ 1-2*ε+δ := by linarith
  have hc' : c^2 ≤ c := by
    have h₁ : c ≤ 1 := le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (by simpa using hc₁)
    nlinarith [mul_nonneg hc (sub_nonneg.mpr h₁)]
  change 1-2*ε+δ ≤ m at hm
  calc
    _ ≤ c^2*(1-2*ε+δ) := by
      have h : 0 ≤ δ*(2*ε-δ) := mul_nonneg hδ (sub_nonneg.mpr hδ')
      have E : c^2 = 1-δ := by dsimp [δ]; ring
      rw [E]
      nlinarith
    _ ≤ c*(1-2*ε+δ) := mul_le_mul_of_nonneg_right hc' ha
    _ ≤ _ := mul_le_mul_of_nonneg_left hm hc

end Green17
