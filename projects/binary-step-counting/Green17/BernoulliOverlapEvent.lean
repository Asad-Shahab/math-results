module
public import Green17.BernoulliOverlapMonotone
public import Mathlib.Data.Fintype.Sigma

/-! Convert a positive squared-overlap expectation to actual product
witnesses on a set of restrictions of quantitative positive mass. -/
public section
open scoped BigOperators
namespace Green17
open Classical

theorem wordProductOverlapSq_le_energy {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) (h1 : ∀ i, ∑ a, w i a = 1) :
    wordProductOverlapSq w f ≤ wordL2Energy w f := by
  unfold wordProductOverlapSq
  apply csSup_le
  · exact ⟨_, fun _ _ => 1, wordProductOverlapSq_factor_one w h1, rfl⟩
  · rintro _ ⟨p,hp,rfl⟩
    have h := finiteWeightedInner_norm_sq_le_weightedSq (fun x : I → S => ∏ i, w i (x i))
        f (wordProductTest p) (fun x => Finset.prod_nonneg fun i _ => hw _ _)
    change _ ≤ wordL2Energy w f * wordL2Energy w (wordProductTest p) at h
    rw [wordL2Energy_productTest w p hp, mul_one] at h
    exact h

theorem wordProductOverlapSq_hasOverlap {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (w : I → S → ℝ) (f : (I → S) → ℂ)
    (h1 : ∀ i, ∑ a, w i a = 1) (d : ℝ)
    (h : d^2 < wordProductOverlapSq w f) :
    hasWordProductOverlap w f d := by
  by_contra hn
  apply (not_le_of_gt h)
  unfold wordProductOverlapSq
  apply csSup_le
  · exact ⟨_, fun _ _ => 1, wordProductOverlapSq_factor_one w h1, rfl⟩
  · rintro _ ⟨p,hp,rfl⟩
    have hb : ‖finiteWeightedInner (fun x : I → S => ∏ i, w i (x i))
        f (wordProductTest p)‖ ≤ d := by
      by_contra! hc
      exact hn ⟨p,hp,hc.le⟩
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2

theorem finite_mass_of_large_score {X : Type*} [Fintype X]
    (μ P : X → ℝ) (U L : ℝ) (hμ : ∀ x, 0 ≤ μ x) (hμ₁ : ∑ x, μ x = 1)
    (hP : ∀ x, P x ≤ U) (hU : 0 < U) (hL : 0 ≤ L)
    (hm : L ≤ ∑ x, μ x * P x) :
    L / (2*U) ≤ ∑ x, if L/2 ≤ P x then μ x else 0 := by
  have H : (∑ x, μ x * P x) ≤
      L/2 + U * (∑ x, if L/2 ≤ P x then μ x else 0) := by
    calc
      _ ≤ ∑ x, (μ x * (L/2) + U * (if L/2 ≤ P x then μ x else 0)) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases h : L/2 ≤ P x
        · simp only [h, ite_true]
          have hh := mul_le_mul_of_nonneg_left (hP x) (hμ x)
          linarith [mul_nonneg (hμ x) (show 0 ≤ L/2 by positivity)]
        · simp only [h, ite_false, mul_zero, add_zero]
          exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (hμ x)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hμ₁,
        one_mul, Finset.mul_sum]
  apply (div_le_iff₀ (show 0 < 2*U by positivity)).2
  linarith only [H, hm, show
    (∑ x, if L/2 ≤ P x then μ x else 0) * (2*U) =
      2*(U * ∑ x, if L/2 ≤ P x then μ x else 0) by ring]

/-- The exact finite space of retained masks and independent outside letters. -/
abbrev BernoulliRestriction (I S : Type*) :=
  Σ k : I → Bool, {i : I // ¬k i = true} → S

@[expose] noncomputable def bernoulliRestrictionMass {I S : Type*}
    [Fintype I] [DecidableEq I] (k : ℝ) (w : I → S → ℝ)
    (a : BernoulliRestriction I S) : ℝ :=
  (∏ i, if a.1 i then k else 1-k) * (∏ i, w i.val (a.2 i))

theorem bernoulliRestrictionMass_nonneg {I S : Type*}
    [Fintype I] [DecidableEq I] (k : ℝ) (hk : 0 ≤ k) (hk' : k ≤ 1)
    (w : I → S → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (a : BernoulliRestriction I S) : 0 ≤ bernoulliRestrictionMass k w a := by
  exact mul_nonneg
    (Finset.prod_nonneg fun i _ => by split; exact hk; exact sub_nonneg.mpr hk')
    (Finset.prod_nonneg fun i _ => hw i.val _)

theorem bernoulliRestrictionMass_total {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (k : ℝ) (w : I → S → ℝ)
    (h1 : ∀ i, ∑ a, w i a = 1) :
    ∑ a : BernoulliRestriction I S, bernoulliRestrictionMass k w a = 1 := by
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ b : I → Bool, (∏ i, if b i then k else 1-k) *
        ∑ a : {i : I // ¬b i = true} → S, ∏ i, w i.val (a i) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
      rfl
    _ = ∑ b : I → Bool, ∏ i, if b i then k else 1-k := by
      apply Finset.sum_congr rfl
      intro b _
      rw [wordProductMass_total (fun i : {i : I // ¬b i = true} => w i.val)
        (fun i => h1 i.val), mul_one]
    _ = 1 := wordProductMass_total (fun (_ : I) (b : Bool) => if b then k else 1-k)
      (fun _ => by simp)

theorem bernoulliMaskOverlapSq_eq_restrictionSum {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (k : ℝ) (w : I → S → ℝ)
    (f : (I → S) → ℂ) :
    bernoulliMaskOverlapSq k w f =
      ∑ a : BernoulliRestriction I S, bernoulliRestrictionMass k w a *
        wordProductOverlapSq (fun i : {i : I // a.1 i = true} => w i.val)
          (maskSlice (fun i => a.1 i = true) f a.2) := by
  rw [Fintype.sum_sigma]
  simp only [bernoulliMaskOverlapSq, maskExpectedOverlapSq, bernoulliRestrictionMass,
    Finset.mul_sum, mul_assoc]


/-- From a positive squared-overlap expectation at any larger Bernoulli
density, get actual unit-coordinate product witnesses at the selected
smaller density with the displayed uniform probability. -/
theorem bernoulliOverlap_witness_mass_of_le_density {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (l h B L : ℝ) (hl : 0 ≤ l) (hlh : l ≤ h) (hh : h ≤ 1)
    (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) (h1 : ∀ i, ∑ a, w i a = 1)
    (hB : 0 < B) (hf : ∀ x, ‖f x‖ ≤ B) (hL : 0 < L)
    (hmean : L ≤ bernoulliMaskOverlapSq h w f) :
    L / (2*B^2) ≤ ∑ a : BernoulliRestriction I S,
      if hasWordProductOverlap (fun i : {i : I // a.1 i = true} => w i.val)
          (maskSlice (fun i => a.1 i = true) f a.2) (√(L/4))
      then bernoulliRestrictionMass l w a else 0 := by
  let μ := bernoulliRestrictionMass l w
  let P (a : BernoulliRestriction I S) := wordProductOverlapSq
    (fun i : {i : I // a.1 i = true} => w i.val) (maskSlice (fun i => a.1 i = true) f a.2)
  have hμ := bernoulliRestrictionMass_nonneg l hl (hlh.trans hh) w hw
  have hP (a : BernoulliRestriction I S) : P a ≤ B^2 := by
    let v (i : {i : I // a.1 i = true}) := w i.val
    let g := maskSlice (fun i => a.1 i = true) f a.2
    exact (wordProductOverlapSq_le_energy v g (fun i => hw i.val) (fun i => h1 i.val)).trans
      (wordL2Energy_bound v g (fun i => hw i.val) (fun i => h1 i.val) B (fun _ => hf _))
  have H := hmean.trans (bernoulliMaskOverlapSq_anti l h hl hlh hh w f hw h1)
  rw [bernoulliMaskOverlapSq_eq_restrictionSum] at H
  refine (finite_mass_of_large_score μ P (B^2) L hμ
    (bernoulliRestrictionMass_total l w h1) hP (by positivity) hL.le H).trans ?_
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : L/2 ≤ P a
  · have he : (√(L/4))^2 < P a := by
      rw [Real.sq_sqrt (by positivity)]
      linarith
    have hg := wordProductOverlapSq_hasOverlap
      (fun i : {i : I // a.1 i = true} => w i.val)
      (maskSlice (fun i => a.1 i = true) f a.2) (fun i => h1 i.val)
      (√(L/4)) he
    simp only [ha, hg, ite_true, μ, le_refl]
  · simp only [ha, ite_false]
    split
    · exact hμ a
    · rfl

end Green17
#print axioms Green17.wordProductOverlapSq_le_energy
#print axioms Green17.wordProductOverlapSq_hasOverlap
#print axioms Green17.finite_mass_of_large_score
#print axioms Green17.bernoulliRestrictionMass_total
#print axioms Green17.bernoulliMaskOverlapSq_eq_restrictionSum
#print axioms Green17.bernoulliOverlap_witness_mass_of_le_density
