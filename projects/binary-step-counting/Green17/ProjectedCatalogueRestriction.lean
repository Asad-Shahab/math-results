module
public import Green17.ProjectedGaussianTerminal
public import Green17.EncodedCatalogueRestriction

public section
open Filter MeasureTheory ProbabilityTheory
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))

variable (R : RoleProjectionData S U D A (originalWindowGenerators S U D A) originalWindowSizes)
local notation "V" => originalWindowGenerators S U D A
local notation "W" => originalWindowSizes

@[expose] noncomputable def projectedBaseRole (p : K × Fin 3) :
    RoleProjectedLabel S U D A V W R × Fin 3 :=
  (RoleProjectedLabel.base S U D A V W R p.1,p.2)

@[expose] noncomputable def projectedBaseRename (z : K) : ℕ → ℕ :=
  encodedCatalogueSubset (projectedBaseRole S U D A R) (projectedBaseRole S U D A R (z,0))

theorem projectedBaseRename_role (z k : K) (j : Fin 3) :
    projectedBaseRename S U D A R z (ternaryMixedRoleLabel k j) =
      ternaryMixedRoleLabel (RoleProjectedLabel.base S U D A V W R k) j :=
  encodedCatalogueSubset_encode _ _ (k,j)

set_option maxHeartbeats 500000 in
theorem projectedBaseRename_map (z : K) (hz : D z = 1)
    (hAz : transportGradeFamilies (fun i => S i × Fin 2) hz (A z) = 0)
    (ν ξ : ProbabilityMeasure (ℕ → ℝ))
    (hν : RoleProjectedMarginals S U D A V W R ν)
    (hξ : TernaryMixedRoleMarginals S U D A ξ) :
    ν.map (coordinateRelabel (projectedBaseRename S U D A R z)) = ξ := by
  let E := RoleProjectedLabel.degree S U D A V W R
  let B := RoleProjectedLabel.family S U D A V W R
  let DE : (K × Fin 3) → ℕ := D ∘ Prod.fst
  let EE : (RoleProjectedLabel S U D A V W R × Fin 3) → ℕ := E ∘ Prod.fst
  let b := ternaryMixedRoleFamily S D A
  let b' := ternaryMixedRoleFamily S E B
  let f := projectedBaseRole S U D A R
  have hd (p) : EE (f p) = DE p := rfl
  have hb (p) : transportGradeFamilies (fun i => S i × ternaryPhaseSupport) (hd p) (b' (f p)) = b p := rfl
  have he : EE (f (z,0)) = 1 := hz
  have hBz : transportGradeFamilies (fun i => S i × ternaryPhaseSupport) he (b' (f (z,0))) = 0 := by
    have H {d : ℕ} (e : d = 1) (T : GradeFamilies (fun i => S i × Fin 2) d)
        (ht : transportGradeFamilies _ e T = 0) :
        transportGradeFamilies _ e (ternaryRoleImage S 0 T) = 0 := by
      subst d
      change T = 0 at ht
      rw [ht]
      apply Subtype.ext
      funext i
      change roleTensorGrade (ternaryRoleSite (S i) 0) 0 = 0
      exact map_zero (roleTensorGradeOperator (ternaryRoleSite (S i) 0) 1)
    exact H hz (A z) hAz
  have h := ambientMarginals_encodedSubset (fun i => S i × ternaryPhaseSupport) U DE EE b b'
      f (f (z,0)) hd hb he hBz ν hν
  exact gaussianCoordinateLaws_unique _ _ _
    (primitiveCoordinateLaws _ U _ _ _ h) (primitiveCoordinateLaws _ U _ _ _ hξ)

#print axioms projectedBaseRename_map
end Green17.PhaseHaar
