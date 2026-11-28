module
public import Green17.ActiveActionMarginal
public import Green17.AgreementMasks
public import Mathlib.Data.Fintype.Powerset

/-! One fresh fair-mask draw can be presented instead as a uniform new
partition and its agreement mask with the previous partition. -/
public section
open scoped BigOperators
namespace Green17

@[expose] def boolKeptFinset {I : Type*} [Fintype I] (b : I → Bool) : Finset I :=
  Finset.univ.filter fun i => b i = true

@[simp] theorem mem_boolKeptFinset {I : Type*} [Fintype I] (b : I → Bool) (i : I) :
    i ∈ boolKeptFinset b ↔ b i = true := by simp [boolKeptFinset]

@[expose] def boolKeptEquiv (I : Type*) [Fintype I] [DecidableEq I] : (I → Bool) ≃ Finset I where
  toFun := boolKeptFinset
  invFun m i := decide (i ∈ m)
  left_inv b := by funext i; cases h : b i <;> simp [h]
  right_inv m := by ext i; simp

abbrev FinsetRestriction (I S : Type*) := Σ m : Finset I, {i : I // i ∉ m} → S

@[expose] def asFinsetRestriction {I S : Type*} [Fintype I]
    (r : BernoulliRestriction I S) : FinsetRestriction I S :=
  ⟨boolKeptFinset r.1,
    fun i => r.2 ⟨i.val,fun hi => i.property ((mem_boolKeptFinset r.1 i.val).2 hi)⟩⟩

theorem bernoulliHalf_finset_expectation {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (w : I → S → ℝ) (F : FinsetRestriction I S → ℝ) :
    (∑ r : BernoulliRestriction I S, bernoulliRestrictionMass (1/2) w r *
      F (asFinsetRestriction r)) =
      ∑ m : Finset I, (Fintype.card (Finset I) : ℝ)⁻¹ *
        ∑ z : {i : I // i ∉ m} → S, outsideWeight m w z * F ⟨m,z⟩ := by
  rw [Fintype.sum_sigma]
  apply Fintype.sum_equiv (boolKeptEquiv I)
  intro b
  let E : {i : I // ¬b i = true} ≃ {i : I // i ∉ boolKeptFinset b} :=
    Equiv.subtypeEquivRight (fun i => not_congr (mem_boolKeptFinset b i).symm)
  let W (z : {i : I // i ∉ boolKeptFinset b} → S) :=
    outsideWeight (boolKeptFinset b) w z * F ⟨boolKeptFinset b,z⟩
  change _ = (Fintype.card (Finset I) : ℝ)⁻¹ * ∑ z, W z
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (wordReindex (S := S) E)
  intro z
  have hconst : (∏ i : I, if b i then (1/2 : ℝ) else 1-1/2) =
      (Fintype.card (Finset I) : ℝ)⁻¹ := by
    simp_rw [show (1 : ℝ)-1/2 = 1/2 by norm_num, ite_self]
    simp [Fintype.card_finset, Nat.cast_pow, one_div]
  have hprod : outsideWeight (boolKeptFinset b) w (wordReindex E z) =
      ∏ i : {i : I // ¬b i = true}, w i.val (z i) :=
    wordReindex_prod E (fun i => w i.val) z
  have he : asFinsetRestriction (⟨b,z⟩ : BernoulliRestriction I S) =
    ⟨boolKeptFinset b, wordReindex E z⟩ := rfl
  simp only [W, bernoulliRestrictionMass, hconst, hprod, he, mul_assoc]

theorem bernoulliHalf_agreement_expectation {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (s : Finset I) (w : I → S → ℝ) (F : FinsetRestriction I S → ℝ) :
    (∑ r : BernoulliRestriction I S, bernoulliRestrictionMass (1/2) w r *
      F (asFinsetRestriction r)) =
      ∑ t : Finset I, (Fintype.card (Finset I) : ℝ)⁻¹ *
        ∑ z : {i : I // i ∉ agreementMask s t} → S,
          outsideWeight (agreementMask s t) w z * F ⟨agreementMask s t,z⟩ := by
  rw [bernoulliHalf_finset_expectation]
  exact (agreementMask_uniform s (fun m => (Fintype.card (Finset I) : ℝ)⁻¹ *
    ∑ z : {i : I // i ∉ m} → S, outsideWeight m w z * F ⟨m,z⟩)).symm

end Green17
#print axioms Green17.bernoulliHalf_finset_expectation
#print axioms Green17.bernoulliHalf_agreement_expectation
