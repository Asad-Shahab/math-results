module
public import Green17.TernaryProjectedFloor

public section
open Filter MeasureTheory ProbabilityTheory Matrix WithLp
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)
variable {J : Type} [Fintype J] [DecidableEq J]

include hU in
/-- Each role's marginal of the normalized finite projected head is
standard Gaussian, even though the three-role joint head can be singular. -/
theorem RoleProjectedCatalogue_finiteHead_roleLaw (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : RoleProjectedMarginals S U D A v m R ν) (n : ℕ)
    (f : J ↪ RoleProjectedHead S U D A v m R n) (j : Fin 3) :
    ((ν : Measure (ℕ → ℝ)).map (fun x => toLp 2 (fun p : J =>
      x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n (f p)) j)))) =
      stdGaussian (EuclideanSpace ℝ J) := by
  let idx (p : J) := ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n (f p)) j
  change (ν.map (fun x => toLp 2 (fun p : J => x (idx p))) : Measure (EuclideanSpace ℝ J)) = _
  rw [hν J idx, ← multivariateGaussian_zero_one]
  congr 1
  ext p q
  change primitiveListCovariance _ U
    (ternaryMixedRoleDegree (RoleProjectedLabel.degree S U D A v m R))
    (ternaryMixedRoleCatalogue S (RoleProjectedLabel.degree S U D A v m R)
       (RoleProjectedLabel.family S U D A v m R)) (idx p) (idx q) = _
  rw [ternaryMixedRole_sameRoleCovariance S U hU]
  simp only [Matrix.one_apply]
  exact RoleProjectedCatalogue_head_normal S U D A v m R n f p q

#print axioms RoleProjectedCatalogue_finiteHead_roleLaw
end Green17.PhaseHaar
