module
public import Green17.RoleCatalogueCovariance
public import Green17.PrimitiveCoordinateIndependence

public section
open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
namespace Green17.SymmetricChaos

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (D : K → ℕ) (A : ∀ k, GradeFamilies S (D k))

@[expose] noncomputable def dependentCatalogueDegrees (n : ℕ) : ℕ :=
  (Function.partialInv (Encodable.encode : K → ℕ) n).elim 1 D

@[expose] noncomputable def dependentCatalogueLift (o : Option K) : GradeFamilies S (o.elim 1 D) :=
  match o with
  | none => 0
  | some k => A k

@[expose] noncomputable def dependentCatalogueFamily (n : ℕ) :
    GradeFamilies S (dependentCatalogueDegrees D n) :=
  dependentCatalogueLift S D A (Function.partialInv (Encodable.encode : K → ℕ) n)

theorem dependentCatalogueDegrees_encode (k : K) :
    dependentCatalogueDegrees D (Encodable.encode k) = D k := by
  unfold dependentCatalogueDegrees
  rw [Function.partialInv_left Encodable.encode_injective]
  rfl

theorem dependentCatalogueFamily_encode (k : K) :
    transportGradeFamilies S (dependentCatalogueDegrees_encode D k)
      (dependentCatalogueFamily S D A (Encodable.encode k)) = A k := by
  have he (x y : Option K) (h : x=y) :
      transportGradeFamilies S (congrArg (fun o : Option K => o.elim 1 D) h)
        (dependentCatalogueLift S D A x) = dependentCatalogueLift S D A y := by subst y; rfl
  exact he _ _ (Function.partialInv_left Encodable.encode_injective k)

theorem dependentCatalogue_pos (hD : ∀ k, 0 < D k) (n : ℕ) :
    0 < dependentCatalogueDegrees D n := by
  unfold dependentCatalogueDegrees
  cases Function.partialInv (Encodable.encode : K → ℕ) n with
  | none => exact Nat.one_pos
  | some k => exact hD k

theorem dependentCatalogue_primitive
    (hA : ∀ k, gradeClass S U (D k) (A k) ∈ (HilbertUltra.decomposables (lowerGradeGenerators S U (D k)))ᗮ)
    (n : ℕ) :
    gradeClass S U (dependentCatalogueDegrees D n) (dependentCatalogueFamily S D A n) ∈
       (HilbertUltra.decomposables (lowerGradeGenerators S U (dependentCatalogueDegrees D n)))ᗮ := by
  unfold dependentCatalogueFamily dependentCatalogueDegrees
  cases Function.partialInv (Encodable.encode : K → ℕ) n with
  | none =>
    change HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := S i) 1) U 0 ∈ _
    rw [map_zero]
    exact Submodule.zero_mem _
  | some k => exact hA k

theorem dependentCatalogue_covariance_encode (k l : K) :
    primitiveListCovariance S U (dependentCatalogueDegrees D) (dependentCatalogueFamily S D A)
        (Encodable.encode k) (Encodable.encode l) = primitivePairCovariance S U (A k) (A l) := by
  let Q := dependentCatalogueFamily S D A
  change primitivePairCovariance S U (Q (Encodable.encode k)) (Q (Encodable.encode l)) = _
  exact (primitivePairCovariance_transport S U (Q (Encodable.encode k)) (Q (Encodable.encode l))
      (dependentCatalogueDegrees_encode D k) (dependentCatalogueDegrees_encode D l)).symm.trans (by
        rw [dependentCatalogueFamily_encode S D A k,dependentCatalogueFamily_encode S D A l])

/-- Countably many labelled primitives of possibly different grades can be
enrolled simultaneously. Every label keeps its genuine covariance. -/
theorem exists_dependentCatalogue_model (hD : ∀ k, 0 < D k)
    (hA : ∀ k, gradeClass S U (D k) (A k) ∈ (HilbertUltra.decomposables (lowerGradeGenerators S U (D k)))ᗮ) :
    ∃ ν : ProbabilityMeasure (ℕ → ℝ),
      Tendsto (countablePrimitiveProbability S (dependentCatalogueDegrees D)
        (dependentCatalogueFamily S D A)) (U : Filter ℕ) (nhds ν) ∧
      AmbientMarginals S U (dependentCatalogueDegrees D) (dependentCatalogueFamily S D A) ν :=
  exists_countable_primitive_model S U (dependentCatalogueDegrees D) (dependentCatalogue_pos D hD)
    (dependentCatalogueFamily S D A) (dependentCatalogue_primitive S U D A hA)

#print axioms exists_dependentCatalogue_model
#print axioms dependentCatalogue_covariance_encode
end Green17.SymmetricChaos
