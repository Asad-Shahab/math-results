module
public import Green17.ExteriorPhaseFrequent
public import Green17.TernaryLatentEvent
public import Green17.TernaryLocalProductInverse

/-! Convert the checked exact local inverse to the parent/source law used in
the global phase argument. -/
public section
open scoped BigOperators
namespace Green17
open Classical TernaryRestrictionPairLaw

theorem phaseSliceScore_bool_eq {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (a : I → Bool) (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (z : Exterior a → S) :
    phaseSliceScore (fun i => a i = true) w f P z =
      phaseSliceScore (fun i => i ∈ maskFinset a) w f P (maskExteriorWord a z) := by
  have h (i : I) : a i = true ↔ i ∈ maskFinset a := by simp [maskFinset]
  have e := phaseSliceScore_congr_restrict (fun i => a i = true) (fun i => i ∈ maskFinset a) h w f P z
  refine e.trans ?_
  congr 1

theorem boolSection_unitOverlap_exists {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (a : I → Bool) (w : I → S → ℝ) (f : (I → S) → ℂ) (z : Exterior a → S) (τ : ℝ) :
    hasWordUnitPhaseOverlap (fun i : {i : I // a i = true} => w i.val)
      (maskSlice (fun i => a i = true) f z) τ ↔
        ∃ P : UnitPhaseWord I S, τ ≤ phaseSliceScore (fun i => i ∈ maskFinset a) w f P.val
          (maskExteriorWord a z) := by
  constructor
  · rintro ⟨P,hP,hc⟩
    let Q (i : I) (s : S) := if hi : a i = true then P ⟨i,hi⟩ s else 1
    have hQ (i : I) (s : S) : ‖Q i s‖ = 1 := by
      unfold Q
      split
      · exact hP _ _
      · exact norm_one
    refine ⟨⟨Q,hQ⟩,?_⟩
    rw [← phaseSliceScore_bool_eq]
    unfold phaseSliceScore
    have he : (fun i : {i : I // a i = true} => Q i.val) = P := by
      funext i s
      simp [Q, i.property]
    simpa only [he] using hc
  · rintro ⟨P,hc⟩
    refine ⟨fun i => P.val i.val,fun i => P.property i.val,?_⟩
    rw [← phaseSliceScore_bool_eq] at hc
    exact hc

theorem local_unit_witness_mass_source {n : ℕ} (r τ : ℝ) (f : (Fin n → Fin 3) → ℂ) :
    (∑ b : BernoulliRestriction (Fin n) (Fin 3),
      if hasWordUnitPhaseOverlap (fun i => symUniform (I := Fin n) i.val)
        (maskSlice (fun i => b.1 i = true) f b.2) τ
      then bernoulliRestrictionMass r symUniform b else 0) =
    ∑ a : Fin n → Bool, bernoulliWordMass r a *
      ∑ z : OldExterior a, uniformWord z *
        (if ∃ P : UnitPhaseWord (Fin n) (Fin 3),
          τ ≤ phaseSliceScore (fun i => i ∈ maskFinset a) symUniform f P.val (maskExteriorWord a z)
         then 1 else 0) := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  have h := boolSection_unitOverlap_exists a (symUniform (I := Fin n)) f z τ
  by_cases he : ∃ P : UnitPhaseWord (Fin n) (Fin 3),
      τ ≤ phaseSliceScore (fun i => i ∈ maskFinset a) symUniform f P.val (maskExteriorWord a z)
  · rw [ite_eq_left (h.mpr he),ite_eq_left he,mul_one]
    unfold bernoulliRestrictionMass uniformWord
    rfl
  · rw [ite_eq_right (fun hv => he (h.mp hv)),ite_eq_right he,mul_zero,mul_zero]

#print axioms local_unit_witness_mass_source
end Green17
