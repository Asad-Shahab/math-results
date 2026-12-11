module
public import Green17.DependentPrimitiveCatalogue
public import Green17.TernaryRoleSplitIndependence

public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace ProbabilityTheory
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (D : K → ℕ)
variable (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))

@[expose] noncomputable def ternaryMixedRoleFamily (p : K × Fin 3) :
    GradeFamilies (fun i => S i × ternaryPhaseSupport) (D p.1) :=
  ternaryRoleImage S p.2 (A p.1)

noncomputable abbrev ternaryMixedRoleDegree :=
  dependentCatalogueDegrees (D ∘ (Prod.fst : K × Fin 3 → K))

noncomputable abbrev ternaryMixedRoleCatalogue :=
  dependentCatalogueFamily (fun i => S i × ternaryPhaseSupport) (D ∘ Prod.fst)
    (ternaryMixedRoleFamily S D A)

@[expose] def ternaryMixedRoleLabel (k : K) (j : Fin 3) : ℕ :=
  Encodable.encode (k,j)

noncomputable abbrev TernaryMixedRoleMarginals (ν : ProbabilityMeasure (ℕ → ℝ)) : Prop :=
  AmbientMarginals (fun i => S i × ternaryPhaseSupport) U
    (ternaryMixedRoleDegree D) (ternaryMixedRoleCatalogue S D A) ν

theorem exists_ternaryMixedRole_model (hD : ∀ k, 0 < D k)
    (hA : ∀ k, gradeClass _ U (D k) (A k) ∈ rolePrimitiveSpace S U (D k)) :
    ∃ ν : ProbabilityMeasure (ℕ → ℝ),
      Tendsto (countablePrimitiveProbability (fun i => S i × ternaryPhaseSupport)
        (ternaryMixedRoleDegree D) (ternaryMixedRoleCatalogue S D A)) (U : Filter ℕ) (𝓝 ν) ∧
      TernaryMixedRoleMarginals S U D A ν :=
  exists_dependentCatalogue_model _ U _ _
    (fun p : K × Fin 3 => hD p.1)
    (fun p => ternaryRoleImage_primitive S U (D p.1) p.2 (A p.1) (hA p.1))

theorem ternaryMixedRole_covariance_label (a b : K) (j l : Fin 3) :
    primitiveListCovariance (fun i => S i × ternaryPhaseSupport) U
      (ternaryMixedRoleDegree D) (ternaryMixedRoleCatalogue S D A)
      (ternaryMixedRoleLabel a j) (ternaryMixedRoleLabel b l) =
      primitivePairCovariance _ U (ternaryRoleImage S j (A a)) (ternaryRoleImage S l (A b)) :=
  dependentCatalogue_covariance_encode _ U _ (ternaryMixedRoleFamily S D A) (a,j) (b,l)

theorem ternaryMixedRole_covariance_unequalGrade (a b : K) (j l : Fin 3) (h : D b ≠ D a) :
    primitiveListCovariance (fun i => S i × ternaryPhaseSupport) U
      (ternaryMixedRoleDegree D) (ternaryMixedRoleCatalogue S D A)
      (ternaryMixedRoleLabel a j) (ternaryMixedRoleLabel b l) = 0 := by
  rw [ternaryMixedRole_covariance_label S U D A]
  simp only [primitivePairCovariance,dite_eq_right h]

#print axioms exists_ternaryMixedRole_model
end Green17.PhaseHaar
