module
public import Green17.LocalToProductWitness
public import Green17.GaussianProductUpgrade

/-! Upgrade local ternary witnesses to unit-modulus factors. -/
public section
open scoped BigOperators
namespace Green17
open Classical

@[expose] def hasWordUnitPhaseOverlap {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (δ : ℝ) : Prop :=
  ∃ q : I → S → ℂ, (∀ i x, ‖q i x‖ = 1) ∧
    δ ≤ ‖finiteWeightedInner (fun z : I → S => ∏ i, w i (z i)) f (wordProductTest q)‖

private theorem phaseProductTest_conj {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ) :
    phaseProductTest (fun x => ((∏ i, w i (x i) : ℝ) : ℂ)*f x) (fun i a => star (P i a)) =
      finiteWeightedInner (fun z : I → S => ∏ i, w i (z i)) f (wordProductTest P) := by
  simp only [phaseProductTest,finiteWeightedInner,wordProductTest,star_prod,mul_assoc]

theorem hasWordUnitPhaseOverlap_of_productOverlap {I S : Type*} [Fintype I]
    [DecidableEq I] [Fintype S] (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (d : ℝ) (hd : 0 < d) (h : hasWordProductOverlap w f d) :
    hasWordUnitPhaseOverlap w f (gaussianProductUpgradeBound (min d 1)) := by
  obtain ⟨P,hP,hPcor⟩ := h
  have hF4 : ∑ x : I → S, (∏ i, w i (x i)) * ‖f x‖^4 ≤ 1 := by
    calc
      _ ≤ ∑ x : I → S, ∏ i, w i (x i) := by
        apply Finset.sum_le_sum
        intro x _
        exact mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => hw i (x i))
          (pow_le_one₀ (norm_nonneg _) (hf x))
      _ = _ := wordProductMass_total w hw1
  obtain ⟨q,hq,hqcor⟩ := gaussianUnitProductUpgrade w f (fun i a => star (P i a))
    (min d 1) (lt_min hd zero_lt_one) (min_le_right _ _) hw hw1 hF4
    (fun i => by simpa only [norm_star] using (hP i).le)
    ((min_le_left _ _).trans (by simpa only [phaseProductTest_conj] using hPcor))
  refine ⟨fun i a => star (q i a), fun i a => by rw [norm_star,hq],?_⟩
  rw [← phaseProductTest_conj]
  simpa only [star_star] using hqcor

/-- Conditional finite ternary inverse with genuine unit-modulus local
factors, ready for the local-to-global agreement step. -/
theorem ternary_correlation_unitPhaseWitness_of_swapInverse
    (hinv : ∀ q : ℝ, 0 < q → SwapBandInverse q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ l d μ : ℝ, 0 < l ∧ l < 1 ∧ 0 < d ∧ 0 < μ ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (f g h : (I → Sym3) → ℂ),
        (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
        ε ≤ ‖tensorCorr ternaryBaseMass g f h‖ →
        μ ≤ ∑ b : BernoulliRestriction I Sym3,
          if hasWordUnitPhaseOverlap symUniform (maskSlice (fun i => b.1 i = true) f b.2) d
          then bernoulliRestrictionMass l symUniform b else 0 := by
  obtain ⟨l,d,μ,hl,hl1,hd,hμ,H⟩ := ternary_correlation_productWitness_of_swapInverse hinv ε hε
  refine ⟨l,gaussianProductUpgradeBound (min d 1),μ,hl,hl1,
    gaussianProductUpgradeBound_pos (lt_min hd zero_lt_one),hμ,?_⟩
  intro I _ _ f g h hf hg hh hcor
  apply (H f g h hf hg hh hcor).trans
  apply Finset.sum_le_sum
  intro b _
  by_cases hx : hasWordProductOverlap symUniform (maskSlice (fun i => b.1 i = true) f b.2) d
  · have hu : hasWordUnitPhaseOverlap symUniform (maskSlice (fun i => b.1 i = true) f b.2)
        (gaussianProductUpgradeBound (min d 1)) :=
      hasWordUnitPhaseOverlap_of_productOverlap symUniform _
        symUniform_nonneg (fun _ => by simp [symUniform,Sym3]) (fun _ => hf _) d hd hx
    rw [ite_eq_left hx,ite_eq_left hu]
  · rw [ite_eq_right hx]
    split
    · exact bernoulliRestrictionMass_nonneg l hl.le hl1.le symUniform symUniform_nonneg b
    · rfl

end Green17
