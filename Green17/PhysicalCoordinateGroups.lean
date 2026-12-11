module
public import Green17.PhysicalRoleSupport
public import Green17.PrimitiveCoordinateIndependence

public section
open Filter MeasureTheory ProbabilityTheory
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (D : K → ℕ)
variable (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))

/-- Every disjoint physical block gives a Gaussian process independent of
the other blocks, even when all three role copies are included in each. -/
theorem ternaryMixedRole_physical_groups_independent
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : TernaryMixedRoleMarginals S U D A ν)
    (hD : ∀ k, 0 < D k)
    {T : Type} {Q : T → Type}
    (p : ∀ t, Q t → K) (P : ∀ t i, Set (S i))
    (hdisj : ∀ t u, t ≠ u → ∀ᶠ i in (U : Filter ℕ), Disjoint (P t i) (P u i))
    (hP : ∀ t a, ∀ᶠ i in (U : Filter ℕ), gradeSiteSupported (P t i) ((A (p t a)).val i)) :
    iIndepFun (fun t (x : ℕ → ℝ) (j : Q t × Fin 3) =>
      x (ternaryMixedRoleLabel (p t j.1) j.2)) (ν : Measure (ℕ → ℝ)) := by
  refine primitiveCoordinateLaws_indep_groups (fun i => S i × ternaryPhaseSupport) U
    (ternaryMixedRoleDegree D) (ternaryMixedRoleCatalogue S D A) ν hν
    (fun t (j : Q t × Fin 3) => ternaryMixedRoleLabel (p t j.1) j.2) ?_
  intro t u h a b
  rw [ternaryMixedRole_covariance_label S U D A]
  apply ternaryRoleImage_disjoint_covariance S U (hD _) (P t) (P u)
  filter_upwards [hdisj t u h,hP t a.1,hP u b.1] with i h1 h2 h3
  exact ⟨h1,h2,h3⟩

#print axioms ternaryMixedRole_physical_groups_independent
end Green17.PhaseHaar
