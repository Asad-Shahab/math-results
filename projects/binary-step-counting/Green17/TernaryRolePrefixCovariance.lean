module
public import Green17.TernaryLimitCrossGram

public section
open Filter
open scoped InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.ReducingPrefix

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (d : ℕ) (v : ℕ → GradeLimit (fun i => S i × Fin 2) U d)

noncomputable abbrev ternaryRolePrefix (m : ℕ) :=
  sixOrbitPrefix (ternaryLimitRotation S U d) v m

include hU
theorem ternaryRolePrefix_crossCovariance_zero (m : ℕ) (j l : Fin 3)
    (a b : GradeFamilies (fun i => S i × Fin 2) d)
    (ha : gradeClass _ U d a ∈ ternaryRolePrefix S U d v m)
    (hb : gradeClass _ U d b ∈ (ternaryRolePrefix S U d v m)ᗮ) :
    primitivePairCovariance _ U (ternaryRoleImage S j a) (ternaryRoleImage S l b) = 0 ∧
    primitivePairCovariance _ U (ternaryRoleImage S j b) (ternaryRoleImage S l a) = 0 := by
  have h := sixOrbitPrefix_cross_zero
    (ternaryLimitRotation S U d) (ternaryLimitRotation_six S U hU d)
    (ternaryLimitRotation_adjoint S U hU d) v m (roleRotationPower j l) _ _ ha hb
  simp only [primitivePairCovariance,dite_eq_left rfl,primitiveCovarianceLimit]
  have eq1 : transportGradeFamilies (fun i => S i × ternaryPhaseSupport) (rfl : d=d)
      (ternaryRoleImage S l b) = ternaryRoleImage S l b := rfl
  have eq2 : transportGradeFamilies (fun i => S i × ternaryPhaseSupport) (rfl : d=d)
      (ternaryRoleImage S l a) = ternaryRoleImage S l a := rfl
  rw [eq1,eq2]
  change ((d.factorial : ℝ) *
    ⟪gradeClass _ U d (ternaryRoleImage S j a), gradeClass _ U d (ternaryRoleImage S l b)⟫_ℝ = 0) ∧
    ((d.factorial : ℝ) *
    ⟪gradeClass _ U d (ternaryRoleImage S j b), gradeClass _ U d (ternaryRoleImage S l a)⟫_ℝ = 0)
  rw [ternaryLimitRole_crossInner S U hU j l d a b,ternaryLimitRole_crossInner S U hU j l d b a,
    h.1,h.2]
  simp

#print axioms ternaryRolePrefix_crossCovariance_zero
end Green17.PhaseHaar
