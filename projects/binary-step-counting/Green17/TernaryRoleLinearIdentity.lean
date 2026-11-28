module
public import Green17.TernaryRoleSameMarginal
public import Green17.CoordinateLinearRelation

public section
open MeasureTheory Filter ProbabilityTheory Matrix
open scoped InnerProductSpace BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable {K : Type} [Encodable K] (D : K → ℕ)
  (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))

theorem primitivePairCovariance_homogeneousSum_zero {J : Type} [Fintype J]
    (d : ℕ) (f : J → K) (hD : ∀ j, D (f j) = d) (c : J → ℝ)
    (hz : ∑ j, c j • gradeClass _ U d
      (transportGradeFamilies (fun i => S i × Fin 2) (hD j) (A (f j))) = 0) :
    c ⬝ᵥ ((Matrix.of (fun a b => primitivePairCovariance _ U (A (f a)) (A (f b)))) *ᵥ c) = 0 := by
  let V (j : J) := transportGradeFamilies (fun i => S i × Fin 2) (hD j) (A (f j))
  let x (j : J) := gradeClass _ U d (V j)
  have hc (a b : J) : primitivePairCovariance (fun i => S i × Fin 2) U (A (f a)) (A (f b)) =
      (d.factorial : ℝ) * ⟪x a,x b⟫_ℝ := by
    rw [← primitivePairCovariance_transport _ U _ _ (hD a) (hD b)]
    exact primitivePairCovariance_same_grade _ U d (V a) (V b)
  change ∑ a, c a * ∑ b, primitivePairCovariance _ U (A (f a)) (A (f b)) * c b = 0
  simp only [hc]
  calc
    _ = (d.factorial : ℝ) * ⟪∑ a, c a • x a,∑ b, c b • x b⟫_ℝ := by
      simp only [sum_inner,inner_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      rw [real_inner_smul_left (x b) (c a • x a) (c b),
        real_inner_smul_right (x b) (x a) (c a),real_inner_comm (x a) (x b)]
      ring
    _ = 0 := by rw [show ∑ j, c j • x j = 0 from hz,inner_zero_left,mul_zero]

include hU in
/-- Any exact finite linear identity between same-grade limit primitives is
satisfied almost surely by each role's coordinates in the common catalogue. -/
theorem ternaryMixedRole_linearIdentity_ae
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : TernaryMixedRoleMarginals S U D A ν)
    {J : Type} [Fintype J] [DecidableEq J] (j : Fin 3)
    (d : ℕ) (f : J → K) (hD : ∀ a, D (f a) = d) (c : J → ℝ)
    (hz : ∑ a, c a • gradeClass _ U d
      (transportGradeFamilies (fun i => S i × Fin 2) (hD a) (A (f a))) = 0) :
    ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∑ a, c a * x (ternaryMixedRoleLabel (f a) j) = 0 := by
  let β (i : ℕ) := S i × ternaryPhaseSupport
  let E := ternaryMixedRoleDegree D
  let B := ternaryMixedRoleCatalogue S D A
  let C := primitiveListCovariance β U E B
  let g (a : J) := ternaryMixedRoleLabel (f a) j
  apply gaussianCoordinateLaws_linear_relation ν C (primitiveCoordinateLaws β U E B ν hν) g c
  · exact primitive_covariance_posSemidef β U (E ∘ g) (fun a => B (g a))
  · have hc : (Matrix.of (fun a b => C (g a) (g b))) =
        Matrix.of (fun a b => primitivePairCovariance _ U (A (f a)) (A (f b))) := by
      ext a b
      exact ternaryMixedRole_sameRoleCovariance S U hU D A (f a) (f b) j
    rw [hc]
    exact primitivePairCovariance_homogeneousSum_zero S U D A d f hD c hz

#print axioms ternaryMixedRole_linearIdentity_ae
end Green17.PhaseHaar
