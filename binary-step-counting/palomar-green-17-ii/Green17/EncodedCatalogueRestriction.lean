module
public import Green17.AmbientGaussianRestriction
public import Green17.DependentPrimitiveCatalogue

public section
open Filter MeasureTheory
namespace Green17.SymmetricChaos

variable {J K : Type} [Encodable J] [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (U : Ultrafilter ℕ)
variable (D : J → ℕ) (E : K → ℕ)
variable (A : ∀ j, GradeFamilies S (D j)) (B : ∀ k, GradeFamilies S (E k))

@[expose] noncomputable def encodedCatalogueSubset (f : J → K) (z : K) (n : ℕ) : ℕ :=
  Encodable.encode ((Function.partialInv (Encodable.encode : J → ℕ) n).elim z f)

theorem encodedCatalogueSubset_encode (f : J → K) (z : K) (j : J) :
    encodedCatalogueSubset f z (Encodable.encode j) = Encodable.encode (f j) := by
  unfold encodedCatalogueSubset
  rw [Function.partialInv_left Encodable.encode_injective]
  rfl

/-- An enlarged mixed-grade catalogue retains the original, including all
the old unused coordinate numbers, by reading one actual zero label there. -/
theorem ambientMarginals_encodedSubset (f : J → K) (z : K)
    (hd : ∀ j, E (f j) = D j)
    (hb : ∀ j, transportGradeFamilies S (hd j) (B (f j)) = A j)
    (hz : E z = 1) (hBz : transportGradeFamilies S hz (B z) = 0)
    (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : AmbientMarginals S U (dependentCatalogueDegrees E) (dependentCatalogueFamily S E B) ν) :
    AmbientMarginals S U (dependentCatalogueDegrees D) (dependentCatalogueFamily S D A)
      (ν.map (coordinateRelabel (encodedCatalogueSubset f z))) := by
  let q := encodedCatalogueSubset f z
  let label (p : Option J) : K := p.elim z f
  have hd' (p : Option J) : E (label p) = p.elim 1 D := by
    cases p with
    | none => exact hz
    | some j => exact hd j
  have hb' (p : Option J) :
      transportGradeFamilies S (hd' p) (B (label p)) = dependentCatalogueLift S D A p := by
    cases p with
    | none => exact hBz
    | some j => exact hb j
  have d' (n : ℕ) : dependentCatalogueDegrees E (q n) = dependentCatalogueDegrees D n :=
    (dependentCatalogueDegrees_encode E (label _)).trans (hd' _)
  have ht (n : ℕ) : transportGradeFamilies S (d' n) (dependentCatalogueFamily S E B (q n)) =
      dependentCatalogueFamily S D A n := by
    let p := Function.partialInv (Encodable.encode : J → ℕ) n
    let l := label p
    let α := dependentCatalogueDegrees_encode E l
    let β := hd' p
    have hs {d e w : ℕ} (h : d = e) (h' : e = w) (u : GradeFamilies S d) :
        transportGradeFamilies S (h.trans h') u =
        transportGradeFamilies S h' (transportGradeFamilies S h u) := by subst e w; rfl
    change transportGradeFamilies S (α.trans β) (dependentCatalogueFamily S E B (Encodable.encode l)) =
      dependentCatalogueLift S D A p
    rw [hs α β]
    rw [show transportGradeFamilies S α (dependentCatalogueFamily S E B (Encodable.encode l)) = B l from
      dependentCatalogueFamily_encode S E B l]
    exact hb' p
  apply ambientMarginals_coordinateRelabel S U _ _ _ _ q ν hν
  exact primitiveListCovariance_coordinateRelabel S U _ _ _ _ q d' ht

#print axioms ambientMarginals_encodedSubset
end Green17.SymmetricChaos
