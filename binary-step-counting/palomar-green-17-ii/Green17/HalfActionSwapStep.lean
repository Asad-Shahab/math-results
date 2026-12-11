module
public import Green17.HalfActionPartition
public import Green17.SwapIterationProbability

/-! The verified frozen-step estimate is a one-step probability bound
for the concrete fresh ambient half-action law. -/
public section
open scoped BigOperators
namespace Green17
open Classical

@[expose] def oneHalfRestriction {I S : Type*} (a : HalfAction I S) : BernoulliRestriction I S :=
  optionAsRestriction (fun i => if (a i).1 then none else some (a i).2)

theorem oneHalfRestriction_expectation {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] (w : I → S → ℝ) (h1 : ∀ i, ∑ a, w i a = 1)
    (F : BernoulliRestriction I S → ℝ) :
    (∑ a : HalfAction I S, halfActionMass w a * F (oneHalfRestriction a)) =
      ∑ r : BernoulliRestriction I S, bernoulliRestrictionMass (1/2) w r * F r := by
  have H := halfAction_restriction_expectation w h1 1 F
  have h (a : Fin 1 → HalfAction I S) :
      optionAsRestriction (halfActionOutput a) = oneHalfRestriction (a default) := by
    congr 1
  simp only [Fintype.prod_unique, h, pow_one] at H
  rw [← H]
  symm
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (HalfAction I S)) _ _ (fun _ => rfl)

/-- The good-update event depends on the current split and the kept word
mask, rather than its unobserved auxiliary new partition label. -/
@[expose] def isGoodKeptHalfStep {I S : Type} [Fintype I] [Fintype S] [DecidableEq I]
    (s : Finset I) (w : I → S → ℝ) (f G : (I → S) → ℂ) (r : ℕ) (C γ : ℝ)
    (R : FinsetRestriction I S) : Prop :=
  let m := R.1
  let w' : ↥m → S → ℝ := fun i => w i.1
  let f' := sliceMask m R.2 f
  ∃ G' : (↥m → S) → ℂ,
    MaskRankLE (r+1) (pullMask m s) G' ∧
    (γ^2/8)*wordL2Energy w f/(C+γ^2/4+1) ≤ wordL2Energy w' f' ∧
    swapResidualPotential w f G C + γ^2/4 ≤ swapResidualPotential w' f' G' C ∧
    wordL2Energy w' (fun x => f' x-G' x) ≤ wordL2Energy w' f'

theorem isGoodKeptHalfStep_agreement {I S : Type} [Fintype I] [Fintype S] [DecidableEq I]
    (s t : Finset I) (w : I → S → ℝ) (f G : (I → S) → ℂ) (r : ℕ) (C γ : ℝ)
    (z : {i : I // i ∉ agreementMask s t} → S) :
    isGoodKeptHalfStep s w f G r C γ ⟨agreementMask s t,z⟩ ↔
      isGoodFrozenStep s t w f G r C γ z :=
  Iff.rfl

theorem swap_good_halfAction_mass {I S : Type} [Fintype I] [Fintype S]
    [DecidableEq I] [DecidableEq S]
    (s : Finset I) (w : I → S → ℝ) (f G : (I → S) → ℂ) (r : ℕ)
    (C γ B : ℝ) (hw : ∀ i a, 0 < w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (hC : 0 < C) (hγ : 0 < γ) (hB : 0 < B) (hf : ∀ x, ‖f x‖ ≤ B)
    (hfE : 0 < wordL2Energy w f) (hr : MaskRankLE r s G)
    (hD : wordL2Energy w (fun x => f x-G x) ≤ wordL2Energy w f)
    (hbig : γ*wordL2Energy w f ≤ √(wordSwapEnergy w (fun x => f x-G x) (fun x => f x-G x))) :
    (γ^2/2)*((γ^2/8)*wordL2Energy w f/((C+γ^2/4+1)*B^2)) ≤
      ∑ a : HalfAction I S,
        if isGoodKeptHalfStep s w f G r C γ (asFinsetRestriction (oneHalfRestriction a))
        then halfActionMass w a else 0 := by
  let F (R : FinsetRestriction I S) := if isGoodKeptHalfStep s w f G r C γ R then (1:ℝ) else 0
  have h₁ := oneHalfRestriction_expectation w hw₁ (fun R => F (asFinsetRestriction R))
  rw [bernoulliHalf_agreement_expectation s w F] at h₁
  have hrw (v : ℝ) (R : FinsetRestriction I S) :
      v * F R = if isGoodKeptHalfStep s w f G r C γ R then v else 0 := by
    unfold F
    split <;> simp
  simp only [hrw,isGoodKeptHalfStep_agreement] at h₁
  rw [h₁]
  exact swap_iteration_success_mass s w f G r C γ B hw hw₁ hC hγ hB hf hfE hr hD hbig

end Green17
#print axioms Green17.oneHalfRestriction_expectation
#print axioms Green17.swap_good_halfAction_mass
