module
public import Green17.EncodedCatalogueRestriction
public import Green17.PhysicalGaussianResidualModel
public import Green17.GlobalComplementForms

public section
open Filter MeasureTheory ProbabilityTheory Matrix
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

abbrev ComplementResidualIndex := (ℕ × ℕ) ⊕ Unit

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i)
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (d : ℕ → ℕ → ℕ) (A : ∀ m k, GradeFamilies (FullRoleSpace N) (d m k))

@[expose] def complementResidualDegree (d : ℕ → ℕ → ℕ) : ComplementResidualIndex → ℕ
  | .inl (m,k) => d m k
  | .inr _ => 1

@[expose] noncomputable def complementResidualFamily :
    ∀ k, GradeFamilies (FullRoleSpace N) (complementResidualDegree d k)
  | .inl (m,k) => A m k
  | .inr _ => 0

@[expose] def complementResidualEmbed :
    GlobalPhysicalLabel (fun _ => ℕ) → PhysicalResidualLabel ℕ ComplementResidualIndex
  | .inl p => .inl p
  | .inr ⟨m,k⟩ => .inr (.inl (.inl (m,k)))

@[expose] def complementResidualRoleEmbed (p : GlobalPhysicalLabel (fun _ => ℕ) × Fin 3) :
    PhysicalResidualLabel ℕ ComplementResidualIndex × Fin 3 := (complementResidualEmbed p.1,p.2)

@[expose] def complementResidualZero : PhysicalResidualLabel ℕ ComplementResidualIndex × Fin 3 :=
  (.inr (.inl (.inr ())),0)

@[expose] noncomputable def complementResidualRename : ℕ → ℕ :=
  encodedCatalogueSubset complementResidualRoleEmbed complementResidualZero

theorem complementResidualRename_role (p : GlobalPhysicalLabel (fun _ => ℕ)) (j : Fin 3) :
    complementResidualRename (ternaryMixedRoleLabel p j) = ternaryMixedRoleLabel (complementResidualEmbed p) j :=
  encodedCatalogueSubset_encode _ _ (p,j)

set_option maxHeartbeats 500000 in
theorem complementResidual_oldMarginals
    (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : TernaryMixedRoleMarginals (fun i => Fin (N i)) U
      (physicalResidualDegree (J := ℕ) (complementResidualDegree d))
      (physicalResidualCatalogue (fun i => Fin (N i)) U hU (globalPhysicalSite N hN)
        (complementResidualDegree d) (complementResidualFamily N d A)) ν) :
    GlobalPhysicalMarginals N hN U (fun _ => ℕ) d A
      (ν.map (coordinateRelabel complementResidualRename)) := by
  let S := fun i => Fin (N i)
  let D := globalPhysicalDegree (fun _ => ℕ) d
  let B := globalPhysicalFamily N hN (fun _ => ℕ) d A
  let D' := physicalResidualDegree (J := ℕ) (complementResidualDegree d)
  let B' := physicalResidualCatalogue S U hU (globalPhysicalSite N hN)
    (complementResidualDegree d) (complementResidualFamily N d A)
  let DE : (GlobalPhysicalLabel (fun _ => ℕ) × Fin 3) → ℕ := D ∘ Prod.fst
  let EE : (PhysicalResidualLabel ℕ ComplementResidualIndex × Fin 3) → ℕ := D' ∘ Prod.fst
  let b := ternaryMixedRoleFamily S D B
  let b' := ternaryMixedRoleFamily S D' B'
  have hd (p) : EE (complementResidualRoleEmbed p) = DE p := by
    rcases p with ⟨(p | ⟨m,k⟩),j⟩ <;> rfl
  have hb (p) : transportGradeFamilies (FullAtomSpace N) (hd p)
      (b' (complementResidualRoleEmbed p)) = b p := by
    rcases p with ⟨(p | ⟨m,k⟩),j⟩ <;> rfl
  have hz : EE complementResidualZero = 1 := rfl
  have hBz : transportGradeFamilies (FullAtomSpace N) hz (b' complementResidualZero) = 0 := by
    change ternaryRoleImage S 0 (0 : GradeFamilies (FullRoleSpace N) 1) = 0
    apply Subtype.ext
    funext i
    change roleTensorGrade (ternaryRoleSite (S i) 0) 0 = 0
    exact map_zero (roleTensorGradeOperator (ternaryRoleSite (S i) 0) 1)
  exact ambientMarginals_encodedSubset (FullAtomSpace N) U DE EE b b'
    complementResidualRoleEmbed complementResidualZero hd hb hz hBz ν hν

set_option maxHeartbeats 600000 in
/-- Every chosen coherent physical limit law can be read exactly inside
the enlarged law, without rechoosing or changing any limit coefficient. -/
theorem exists_complementResidual_extension
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : GlobalPhysicalMarginals N hN U (fun _ => ℕ) d A ν)
    (hD : ∀ m k, 0 < d m k)
    (hA : ∀ m k, gradeClass _ U _ (A m k) ∈ rolePrimitiveSpace (fun i => Fin (N i)) U (d m k)) :
    ∃ ξ : ProbabilityMeasure (ℕ → ℝ),
      TernaryMixedRoleMarginals (fun i => Fin (N i)) U
        (physicalResidualDegree (J := ℕ) (complementResidualDegree d))
        (physicalResidualCatalogue (fun i => Fin (N i)) U hU (globalPhysicalSite N hN)
          (complementResidualDegree d) (complementResidualFamily N d A)) ξ ∧
      IndepFun (physicalResidualRawRead (J := ℕ) (K := ComplementResidualIndex))
        (physicalResidualTailRead (J := ℕ) (K := ComplementResidualIndex)) (ξ : Measure (ℕ → ℝ)) ∧
      ξ.map (coordinateRelabel complementResidualRename) = ν := by
  let S := fun i => Fin (N i)
  let D := complementResidualDegree d
  let B := complementResidualFamily N d A
  have hd (k : ComplementResidualIndex) : 0 < D k := by
    rcases k with ⟨m,k⟩ | ⟨⟩
    · exact hD m k
    · exact Nat.one_pos
  have hb (k : ComplementResidualIndex) : gradeClass _ U _ (B k) ∈ rolePrimitiveSpace S U (D k) := by
    rcases k with ⟨m,k⟩ | ⟨⟩
    · exact hA m k
    · exact degree_one_is_primitive _ U _
  obtain ⟨ξ,hξ,hI⟩ := exists_physicalGaussianResidual_model S U hU (globalPhysicalSite N hN) D B hd hb
  refine ⟨ξ,hξ,hI,?_⟩
  let D₀ := globalPhysicalDegree (fun _ => ℕ) d
  let B₀ := globalPhysicalFamily N hN (fun _ => ℕ) d A
  let E : ℕ → ℕ := ternaryMixedRoleDegree D₀
  let F : ∀ k, GradeFamilies (FullAtomSpace N) (E k) := ternaryMixedRoleCatalogue S D₀ B₀
  exact gaussianCoordinateLaws_unique _ _ _
    (primitiveCoordinateLaws _ U E F _ (complementResidual_oldMarginals N hN U hU d A ξ hξ))
    (primitiveCoordinateLaws _ U E F _ hν)

#print axioms exists_complementResidual_extension
#print axioms complementResidual_oldMarginals
end Green17.PhaseHaar
