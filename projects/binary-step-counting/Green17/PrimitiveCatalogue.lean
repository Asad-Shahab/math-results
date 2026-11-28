module
public import Green17.PrimitiveFiniteForm
public import Mathlib.Data.Nat.Pairing

public section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace Green17.SymmetricChaos

variable (U : Ultrafilter ℕ)
variable (ιn : ℕ → Type*) [∀ i, Fintype (ιn i)] [∀ i, DecidableEq (ιn i)]
variable (F : ℕ → PrimitiveFiniteForm U ιn)

@[expose] noncomputable def primitiveCatalogueIndex (x : Σ n, (F n).J) : ℕ :=
  Nat.pair x.1 ((Fintype.equivFin (F x.1).J) x.2).val

theorem primitiveCatalogueIndex_injective : Function.Injective (primitiveCatalogueIndex U ιn F) := by
  rintro ⟨a,j⟩ ⟨b,k⟩ h
  have hp := congrArg Nat.unpair h
  simp only [primitiveCatalogueIndex,Nat.unpair_pair] at hp
  have hab := congrArg Prod.fst hp
  dsimp at hab
  subst b
  have hjk : j = k :=
    (Fintype.equivFin (F a).J).injective (Fin.ext (congrArg Prod.snd hp))
  subst k
  rfl

@[expose] noncomputable def primitiveCatalogueDegree (o : Option (Σ n, (F n).J)) : ℕ :=
  match o with
  | none => 1
  | some x => (F x.1).D x.2

@[expose] noncomputable def primitiveCatalogueFamily :
    (o : Option (Σ n, (F n).J)) → GradeFamilies ιn (primitiveCatalogueDegree U ιn F o)
  | none => 0
  | some x => (F x.1).B x.2

theorem primitiveCatalogueDegree_pos (o : Option (Σ n, (F n).J)) :
    0 < primitiveCatalogueDegree U ιn F o := by
  cases o with
  | none => exact Nat.one_pos
  | some x => exact (F x.1).pos x.2

theorem primitiveCatalogueFamily_primitive (o : Option (Σ n, (F n).J)) :
    gradeClass ιn U (primitiveCatalogueDegree U ιn F o) (primitiveCatalogueFamily U ιn F o) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιn U (primitiveCatalogueDegree U ιn F o)))ᗮ := by
  cases o with
  | none =>
    change HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := ιn i) 1) U 0 ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιn U 1))ᗮ
    rw [map_zero]
    exact Submodule.zero_mem _
  | some x => exact (F x.1).primitive x.2

theorem canonicalWickLinear_grade_congr {J : Type*} (D E : J → ℕ)
    (A : ∀ j, GradeFamilies ιn (D j)) (B : ∀ j, GradeFamilies ιn (E j))
    (h : ∀ j, D j = E j)
    (hB : ∀ j, transportGradeFamilies ιn (h j) (A j) = B j)
    (i : ℕ) (T : WickLinearCombination J) :
    canonicalWickLinear ιn D A i T = canonicalWickLinear ιn E B i T := by
  have he : D = E := funext h
  subst E
  have hf : A = B := funext hB
  rw [hf]

/-- A countable sequence of finite alphabets nests into one catalogue
without changing any physical expression. Unassigned slots are zero. -/
theorem exists_primitiveCatalogue :
    ∃ (D : ℕ → ℕ) (B : ∀ j, GradeFamilies ιn (D j)) (E : ℕ → AmbientWickExpression),
      (∀ j, 0 < D j) ∧
      (∀ j, gradeClass ιn U (D j) (B j) ∈
        (HilbertUltra.decomposables (lowerGradeGenerators ιn U (D j)))ᗮ) ∧
      ∀ n i, (E n).physical ιn D B i = (F n).physical U ιn i := by
  let c := primitiveCatalogueIndex U ιn F
  let inv := Function.partialInv c
  let D (j : ℕ) := primitiveCatalogueDegree U ιn F (inv j)
  let B (j : ℕ) : GradeFamilies ιn (D j) := primitiveCatalogueFamily U ιn F (inv j)
  let E (n : ℕ) : AmbientWickExpression := {
    J := (F n).J
    idx := fun j => c ⟨n,j⟩
    terms := (F n).terms }
  refine ⟨D,B,E,fun j => primitiveCatalogueDegree_pos U ιn F _, fun j =>
    primitiveCatalogueFamily_primitive U ιn F _, fun n i => ?_⟩
  let f (j : (F n).J) := c ⟨n,j⟩
  unfold AmbientWickExpression.physical
  change canonicalWickLinear ιn (D ∘ f) (fun j => B (f j)) i (F n).terms = _
  have he (j : (F n).J) : inv (f j) = some ⟨n,j⟩ :=
    Function.partialInv_left (primitiveCatalogueIndex_injective U ιn F) ⟨n,j⟩
  have hd (j : (F n).J) : (D ∘ f) j = (F n).D j :=
    congrArg (primitiveCatalogueDegree U ιn F) (he j)
  refine canonicalWickLinear_grade_congr ιn _ _ _ _ hd (fun j => ?_) i _
  change transportGradeFamilies ιn (congrArg (primitiveCatalogueDegree U ιn F) (he j))
    (primitiveCatalogueFamily U ιn F (inv (f j))) = primitiveCatalogueFamily U ιn F (some ⟨n,j⟩)
  have hg (x y : Option (Σ n, (F n).J)) (h : x = y) :
      transportGradeFamilies ιn (congrArg (primitiveCatalogueDegree U ιn F) h)
        (primitiveCatalogueFamily U ιn F x) = primitiveCatalogueFamily U ιn F y := by
    subst y
    rfl
  exact hg _ _ (he j)

#print axioms exists_primitiveCatalogue
end Green17.SymmetricChaos
