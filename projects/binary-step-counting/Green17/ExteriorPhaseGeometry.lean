module
public import Green17.GlobalPhaseChoice
public import Green17.TernaryExteriorCluster

/-! Canonical phase arrays restricted to a fixed exterior sampling mask. -/
public section
open scoped BigOperators
namespace Green17
open Classical TernaryRestrictionPairLaw

@[expose] def maskExteriorIndices {I : Type*} [Fintype I] (a : I → Bool) :
    {i : I // i ∉ maskFinset a} ≃ Exterior a :=
  Equiv.subtypeEquivRight (fun i => by simp [maskFinset])

@[expose] def maskExteriorWord {I S : Type*} [Fintype I] (a : I → Bool) :
    (Exterior a → S) ≃ ({i : I // i ∉ maskFinset a} → S) :=
  (wordReindex (maskExteriorIndices a)).symm

theorem maskExteriorWord_weight {I : Type*} [Fintype I] (a : I → Bool) (y : Exterior a → Fin 3) :
    (∏ i, ternaryNoiseWeight (y i)) =
      ∏ i, ternaryNoiseWeight (maskExteriorWord a y i) := by
  exact Fintype.prod_equiv (maskExteriorIndices a).symm _ _ (fun i => by simp [ternaryNoiseWeight])

@[expose] noncomputable def projectedPhase {I S : Type*} [Fintype I]
    (σ : S) (a : I → Bool) (P : UnitPhaseWord I S) : PhaseVector (I × S) :=
  WithLp.toLp 2 (fun i => if a i.1 then canonicalPhase σ (P.val i.1) i.2 else 0)

theorem projectedPhase_dist_sq {I S : Type*} [Fintype I] [Fintype S]
    (σ : S) (a : I → Bool) (P Q : UnitPhaseWord I S) :
    ‖projectedPhase σ a P-projectedPhase σ a Q‖^2 =
      maskedPhaseDistance (maskFinset a) σ P.val Q.val := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  unfold maskedPhaseDistance
  rw [maskFinset,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : a i = true
  · simp only [hi,ite_true]
    apply Finset.sum_congr rfl
    intro s _
    change ‖(if a i then canonicalPhase σ (P.val i) s else 0) -
      (if a i then canonicalPhase σ (Q.val i) s else 0)‖^2 = _
    simp only [hi,ite_true]
  · simp only [hi,ite_false]
    apply Finset.sum_eq_zero
    intro s _
    change ‖((if a i then canonicalPhase σ (P.val i) s else 0) -
      (if a i then canonicalPhase σ (Q.val i) s else 0))‖^2 = 0
    simp [hi]

end Green17
