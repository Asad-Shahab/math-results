module
public import Green17.PrimitiveCatalogue

public section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace Green17.SymmetricChaos

variable (U : Ultrafilter ℕ) (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]
variable (F : ℕ → PrimitiveFiniteForm U ιn)

@[expose] noncomputable def catalogueDegrees (k : ℕ) : ℕ :=
  primitiveCatalogueDegree U ιn F (Function.partialInv (primitiveCatalogueIndex U ιn F) k)

@[expose] noncomputable def catalogueFamilies (k : ℕ) : GradeFamilies ιn (catalogueDegrees U ιn F k) :=
  primitiveCatalogueFamily U ιn F (Function.partialInv (primitiveCatalogueIndex U ιn F) k)

@[expose] noncomputable def catalogueExpression (n : ℕ) : AmbientWickExpression where
  J := (F n).J
  idx := fun j => primitiveCatalogueIndex U ιn F ⟨n,j⟩
  terms := (F n).terms

theorem catalogueDegrees_pos (k : ℕ) : 0 < catalogueDegrees U ιn F k :=
  primitiveCatalogueDegree_pos U ιn F _

theorem catalogueFamilies_primitive (k : ℕ) :
    gradeClass ιn U _ (catalogueFamilies U ιn F k) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιn U (catalogueDegrees U ιn F k)))ᗮ :=
  primitiveCatalogueFamily_primitive U ιn F _

theorem catalogueDegrees_index (n : ℕ) (j : (F n).J) :
    catalogueDegrees U ιn F (primitiveCatalogueIndex U ιn F ⟨n,j⟩) = (F n).D j :=
  congrArg (primitiveCatalogueDegree U ιn F)
    (Function.partialInv_left (primitiveCatalogueIndex_injective U ιn F) ⟨n,j⟩)

theorem catalogueFamilies_index (n : ℕ) (j : (F n).J) :
    transportGradeFamilies ιn (catalogueDegrees_index U ιn F n j)
      (catalogueFamilies U ιn F (primitiveCatalogueIndex U ιn F ⟨n,j⟩)) = (F n).B j := by
  have hg (x y : Option (Σ n, (F n).J)) (h : x = y) :
      transportGradeFamilies ιn (congrArg (primitiveCatalogueDegree U ιn F) h)
        (primitiveCatalogueFamily U ιn F x) = primitiveCatalogueFamily U ιn F y := by subst y; rfl
  exact hg _ _ (Function.partialInv_left (primitiveCatalogueIndex_injective U ιn F) ⟨n,j⟩)

theorem catalogueExpression_physical (n i : ℕ) :
    (catalogueExpression U ιn F n).physical ιn (catalogueDegrees U ιn F) (catalogueFamilies U ιn F) i =
      (F n).physical U ιn i :=
  canonicalWickLinear_grade_congr ιn _ _ _ _ (catalogueDegrees_index U ιn F n)
    (catalogueFamilies_index U ιn F n) i _

#print axioms catalogueFamilies_index
end Green17.SymmetricChaos
