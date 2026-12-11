module
public import Green17.PhysicalResidualCoupling
public import Green17.GaussianDifferenceSeries
public import Green17.GaussianSeriesSupport

public section
open MeasureTheory Filter Matrix
open scoped InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {L : Type} [Encodable L]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (D : L → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : TernaryMixedRoleMarginals S U D A ν)

@[expose] noncomputable def sameRoleLpCoordinate (j : Fin 3) (k : L) :
    (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ :=
  let E : ℕ → ℕ := ternaryMixedRoleDegree D
  let B : ∀ k, GradeFamilies (fun i => S i × ternaryPhaseSupport) (E k) :=
    ternaryMixedRoleCatalogue S D A
  gaussianCoordinateL2 ν _ (primitiveCoordinateLaws _ U E B ν hν) (ternaryMixedRoleLabel k j)

theorem sameRoleLpCoordinate_ae (j : Fin 3) (k : L) :
    (sameRoleLpCoordinate S U D A ν hν j k : (ℕ → ℝ) → ℝ)
      =ᵐ[(ν : Measure (ℕ → ℝ))] fun x => x (ternaryMixedRoleLabel k j) :=
  by
    let E : ℕ → ℕ := ternaryMixedRoleDegree D
    let B : ∀ k, GradeFamilies (fun i => S i × ternaryPhaseSupport) (E k) :=
      ternaryMixedRoleCatalogue S D A
    exact gaussianCoordinateL2_ae ν _ (primitiveCoordinateLaws _ U E B ν hν) (ternaryMixedRoleLabel k j)

include hU in
theorem sameRoleLpCoordinate_inner (j : Fin 3) (a b : L) :
    ⟪sameRoleLpCoordinate S U D A ν hν j a,sameRoleLpCoordinate S U D A ν hν j b⟫_ℝ =
      primitivePairCovariance _ U (A a) (A b) := by
  let E : ℕ → ℕ := ternaryMixedRoleDegree D
  let B : ∀ k, GradeFamilies (fun i => S i × ternaryPhaseSupport) (E k) :=
    ternaryMixedRoleCatalogue S D A
  let C : ℕ → ℕ → ℝ := primitiveListCovariance (fun i => S i × ternaryPhaseSupport) U E B
  have hps (g : Bool → ℕ) : (Matrix.of (fun a b => C (g a) (g b))).PosSemidef :=
    primitive_covariance_posSemidef _ U (E ∘ g) (fun k => B (g k))
  exact (gaussianCoordinateL2_inner ν C (primitiveCoordinateLaws _ U E B ν hν) hps
    (ternaryMixedRoleLabel a j) (ternaryMixedRoleLabel b j)).trans
    (ternaryMixedRole_sameRoleCovariance S U hU D A a b j)

include hU in
theorem sameRoleLpCoordinate_degreeOne_inner (j : Fin 3) (a b : L)
    (ha : D a = 1) (hb : D b = 1) :
    ⟪sameRoleLpCoordinate S U D A ν hν j a,sameRoleLpCoordinate S U D A ν hν j b⟫_ℝ =
      ⟪gradeClass _ U 1 (transportGradeFamilies _ ha (A a)),
        gradeClass _ U 1 (transportGradeFamilies _ hb (A b))⟫_ℝ := by
  rw [sameRoleLpCoordinate_inner S U hU]
  rw [← primitivePairCovariance_transport _ U (A a) (A b) ha hb,primitivePairCovariance_same_grade]
  simp

include hU in
theorem sameRoleLpCoordinate_eq_of_family_eq (j : Fin 3) (a b : L)
    (h : D a = D b) (hab : transportGradeFamilies _ h (A a) = A b) :
    sameRoleLpCoordinate S U D A ν hν j a = sameRoleLpCoordinate S U D A ν hν j b := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  simp only [inner_sub_left,inner_sub_right,sameRoleLpCoordinate_inner S U hU]
  have h1 := primitivePairCovariance_transport _ U (A a) (A a) h h
  have h2 := primitivePairCovariance_transport _ U (A a) (A b) h rfl
  have h3 := primitivePairCovariance_transport _ U (A b) (A a) rfl h
  rw [hab] at h1
  rw [hab] at h2 h3
  change primitivePairCovariance _ U (A b) (A b) = primitivePairCovariance _ U (A a) (A b) at h2
  change primitivePairCovariance _ U (A b) (A b) = primitivePairCovariance _ U (A b) (A a) at h3
  rw [← h1,← h2,← h3]
  ring

#print axioms sameRoleLpCoordinate_degreeOne_inner
#print axioms sameRoleLpCoordinate_eq_of_family_eq
end Green17.PhaseHaar
