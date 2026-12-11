module
public import Green17.TernaryMixedRoleModel
public import Green17.GaussianSharedRoleCompletion
public import Green17.TernaryPrimitiveCommonFloor

public section
open MeasureTheory Filter ProbabilityTheory
open scoped InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)

include hU
theorem ternaryRoleImage_sameCovariance {d e : ℕ} (j : Fin 3)
    (a : GradeFamilies (fun i => S i × Fin 2) d) (b : GradeFamilies (fun i => S i × Fin 2) e) :
    primitivePairCovariance _ U (ternaryRoleImage S j a) (ternaryRoleImage S j b) =
      primitivePairCovariance _ U a b := by
  by_cases h : e=d
  · subst e
    rw [primitivePairCovariance_same_grade, primitivePairCovariance_same_grade,
      ternaryLimitRole_crossInner S U hU]
    simp [roleDamping,roleRotationPower]
  · simp only [primitivePairCovariance,dite_eq_right h]

variable {K : Type} [Encodable K] (D : K → ℕ)
  (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))

theorem ternaryMixedRole_sameRoleCovariance (k l : K) (j : Fin 3) :
    primitiveListCovariance (fun i => S i × ternaryPhaseSupport) U
      (ternaryMixedRoleDegree D) (ternaryMixedRoleCatalogue S D A)
      (ternaryMixedRoleLabel k j) (ternaryMixedRoleLabel l j) =
      primitivePairCovariance _ U (A k) (A l) := by
  rw [ternaryMixedRole_covariance_label S U D A,ternaryRoleImage_sameCovariance S U hU]

theorem ternaryMixedRole_sameMarginal
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : TernaryMixedRoleMarginals S U D A ν)
    (f : ℕ → K) (j l : Fin 3) :
    ν.map (coordinateRelabel (fun n => ternaryMixedRoleLabel (f n) j)) =
      ν.map (coordinateRelabel (fun n => ternaryMixedRoleLabel (f n) l)) := by
  let β (i : ℕ) := S i × ternaryPhaseSupport
  let E := ternaryMixedRoleDegree D
  let B := ternaryMixedRoleCatalogue S D A
  let C := primitiveListCovariance β U E B
  apply gaussianCoordinateLaws_relabel_same ν C (primitiveCoordinateLaws β U E B ν hν)
  intro a b
  exact (ternaryMixedRole_sameRoleCovariance S U hU D A (f a) (f b) j).trans
    (ternaryMixedRole_sameRoleCovariance S U hU D A (f a) (f b) l).symm

#print axioms ternaryMixedRole_sameMarginal
end Green17.PhaseHaar
