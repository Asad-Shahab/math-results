module
public import Green17.GlobalPhysicalCatalogue
public import Green17.PhysicalComplementEmbedding
public import Green17.RolePrimitiveForm
public import Green17.PrimitiveCatalogueLabels

public section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped Topology Matrix.Norms.L2Operator
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ)

abbrev LocalComplementSpace (m i : ℕ) := physicalTailSites N m i × Fin 2
abbrev FullRoleSpace (i : ℕ) := Fin (N i) × Fin 2
abbrev FullAtomSpace (i : ℕ) := Fin (N i) × ternaryPhaseSupport

instance tailSitesDecidable (m i : ℕ) : DecidablePred (· ∈ physicalTailSites N m i) :=
  fun a => inferInstanceAs (Decidable (m ≤ a.val))
instance tailSitesFintype (m i : ℕ) : Fintype (physicalTailSites N m i) := inferInstance

@[expose] def physicalComplementMatrix (m i : ℕ) :
    Matrix (FullRoleSpace N i) (LocalComplementSpace N m i) ℝ :=
  physicalEmbeddingMatrix (physicalSiteEmbedding (physicalTailSites N m i))

theorem physicalComplementMatrix_isometry (m i : ℕ) :
    (physicalComplementMatrix N m i)ᵀ * physicalComplementMatrix N m i = 1 :=
  physicalEmbeddingMatrix_isometry _

@[expose] noncomputable def physicalPadForm (m : ℕ) (F : PrimitiveFiniteForm U (LocalComplementSpace N m)) :
    PrimitiveFiniteForm U (FullRoleSpace N) :=
  F.roleMap U _ _ (physicalComplementMatrix N m) zero_le_one
    (fun i => roleMatrix_opNorm_le_one _ (physicalComplementMatrix_isometry N m i))
    zero_le_one (fun i => roleMatrix_transpose_opNorm_le_one _ (physicalComplementMatrix_isometry N m i))

theorem physicalPadForm_physical (m : ℕ) (F : PrimitiveFiniteForm U (LocalComplementSpace N m)) (i : ℕ) :
    (physicalPadForm N U m F).physical U _ i =
      roleGaussianPullback (physicalComplementMatrix N m i) (physicalComplementMatrix_isometry N m i)
        (F.physical U _ i) :=
  PrimitiveFiniteForm.roleMap_physical U _ _ F _ _ _ _ _ (physicalComplementMatrix_isometry N m) i

theorem physicalPadForm_supported (m : ℕ) (F : PrimitiveFiniteForm U (LocalComplementSpace N m))
    (j : (physicalPadForm N U m F).J) (i : ℕ) :
    gradeSiteSupported (physicalTailSites N m i) (((physicalPadForm N U m F).B j).val i) := by
  unfold physicalPadForm PrimitiveFiniteForm.roleMap
  exact padding_siteSupported (physicalTailSites N m i) ((F.B j).val i)

variable (F : ∀ m, ℕ → PrimitiveFiniteForm U (LocalComplementSpace N m))
local notation "A" => (fun m => catalogueFamilies U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j)))
local notation "D" => (fun m => catalogueDegrees U (FullRoleSpace N) (fun j => physicalPadForm N U m (F m j)))
local notation "M0" => (fun _ : ℕ => ℕ)

theorem globalComplementForms_supported (m k i : ℕ) :
    gradeSiteSupported (physicalTailSites N m i) ((A m k).val i) := by
  let PF := fun j => physicalPadForm N U m (F m j)
  have H (o : Option (Σ r, (PF r).J)) :
      gradeSiteSupported (physicalTailSites N m i)
        ((primitiveCatalogueFamily U (FullRoleSpace N) PF o).val i) := by
    cases o with
    | none =>
      change gradeSiteSupported (physicalTailSites N m i) (0 : symmetricGrade (ι := FullRoleSpace N i) 1)
      intro _ _
      rfl
    | some j =>
      exact physicalPadForm_supported N U m (F m j.1) j.2 i
  exact H _

theorem exists_globalComplementForms_model :
    ∃ ν : ProbabilityMeasure (ℕ → ℝ),
      GlobalPhysicalMarginals N hN U M0 D A ν := by
  apply exists_globalPhysicalCatalogue N hN U M0 D A
  · exact fun m => catalogueDegrees_pos U _ _
  · exact fun m => catalogueFamilies_primitive U _ _

/-- The finite approximants selected on each physical complement keep
their exact terms and physical interpretation in the one global catalogue. -/
@[expose] noncomputable def globalComplementExpression (m r : ℕ) (l : Fin 3) : AmbientWickExpression where
  J := (F m r).J
  idx := fun j => ternaryMixedRoleLabel
    ((Sum.inr ⟨m,(catalogueExpression U (FullRoleSpace N)
      (fun a => physicalPadForm N U m (F m a)) r).idx j⟩) : GlobalPhysicalLabel M0) l
  terms := (F m r).terms

local notation "GD" => (ternaryMixedRoleDegree (globalPhysicalDegree M0 D))
local notation "GA" => (ternaryMixedRoleCatalogue (fun i => Fin (N i)) (globalPhysicalDegree M0 D)
  (globalPhysicalFamily N hN M0 D A))

theorem globalComplementExpression_physical (m r : ℕ) (l : Fin 3) (i : ℕ) :
    (globalComplementExpression N U F m r l).physical (FullAtomSpace N) GD GA i =
      roleGaussianPullback (ternaryRoleSite (Fin (N i)) l) (ternaryRoleSite_isometry l)
        (roleGaussianPullback (physicalComplementMatrix N m i) (physicalComplementMatrix_isometry N m i)
          ((F m r).physical U _ i)) := by
  let PF := fun a => physicalPadForm N U m (F m a)
  let E := globalComplementExpression N U F m r l
  let k (j : E.J) : GlobalPhysicalLabel M0 :=
    Sum.inr ⟨m,(catalogueExpression U (FullRoleSpace N) PF r).idx j⟩
  let Q := globalPhysicalDegree M0 D
  let H := ternaryMixedRoleFamily (fun i => Fin (N i)) Q (globalPhysicalFamily N hN M0 D A)
  let L : PrimitiveFiniteForm U (FullAtomSpace N) :=
    (PF r).roleMap U _ _ (fun i => ternaryRoleSite (Fin (N i)) l) zero_le_one
      (fun i => roleMatrix_opNorm_le_one _ (ternaryRoleSite_isometry l)) zero_le_one
      (fun i => roleMatrix_transpose_opNorm_le_one _ (ternaryRoleSite_isometry l))
  have he (j : E.J) : GD (E.idx j) = L.D j := by
    exact (dependentCatalogueDegrees_encode (Q ∘ Prod.fst) (k j,l)).trans
      (catalogueDegrees_index U (FullRoleSpace N) PF r j)
  have heF (j : E.J) :
      transportGradeFamilies (FullAtomSpace N) (he j) (GA (E.idx j)) = L.B j := by
    let x := dependentCatalogueDegrees_encode (Q ∘ Prod.fst) (k j,l)
    let y := catalogueDegrees_index U (FullRoleSpace N) PF r j
    have hx := dependentCatalogueFamily_encode (FullAtomSpace N) (Q ∘ Prod.fst) H (k j,l)
    have htrans {d e f : ℕ} (a : d = e) (b : e = f) (z : GradeFamilies (FullAtomSpace N) d) :
        transportGradeFamilies (FullAtomSpace N) (a.trans b) z =
        transportGradeFamilies (FullAtomSpace N) b (transportGradeFamilies (FullAtomSpace N) a z) := by
      subst e f
      rfl
    change transportGradeFamilies (FullAtomSpace N) (x.trans y)
      (dependentCatalogueFamily (FullAtomSpace N) (Q ∘ Prod.fst) H (Encodable.encode (k j,l))) = L.B j
    rw [htrans x y,hx]
    have hmap {d e : ℕ} (h : d=e) (a : GradeFamilies (FullRoleSpace N) d) :
        transportGradeFamilies (FullAtomSpace N) h (ternaryRoleImage (fun i => Fin (N i)) l a) =
          ternaryRoleImage (fun i => Fin (N i)) l (transportGradeFamilies (FullRoleSpace N) h a) := by
      subst e
      rfl
    change transportGradeFamilies (FullAtomSpace N) y (ternaryRoleImage (fun i => Fin (N i)) l
      (catalogueFamilies U (FullRoleSpace N) PF ((catalogueExpression U (FullRoleSpace N) PF r).idx j))) =
      ternaryRoleImage (fun i => Fin (N i)) l ((PF r).B j)
    refine (hmap y _).trans ?_
    exact congrArg (ternaryRoleImage (fun i => Fin (N i)) l) (catalogueFamilies_index U (FullRoleSpace N) PF r j)
  have hEq : E.physical (FullAtomSpace N) GD GA i = L.physical U (FullAtomSpace N) i :=
    canonicalWickLinear_grade_congr (FullAtomSpace N) _ _ _ _ he heF i _
  rw [show globalComplementExpression N U F m r l = E from rfl,hEq]
  unfold L
  rw [PrimitiveFiniteForm.roleMap_physical U _ _ _ _ _ _ _ _ (fun _ => ternaryRoleSite_isometry l),
      physicalPadForm_physical]

#print axioms globalComplementExpression_physical
end Green17.PhaseHaar
