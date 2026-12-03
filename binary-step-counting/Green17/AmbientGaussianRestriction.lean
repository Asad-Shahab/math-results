module
public import Green17.GaussianCoordinateRelabel
public import Green17.PrimitiveCoordinateIndependence
public import Green17.RoleCatalogueCovariance

public section
open MeasureTheory Filter Matrix WithLp
namespace Green17.SymmetricChaos

variable {I : Type*} (S : I → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter I)
variable (D E : ℕ → ℕ)
variable (A : ∀ n, GradeFamilies S (D n)) (B : ∀ n, GradeFamilies S (E n))
variable (f : ℕ → ℕ)

/-- A larger common catalogue retains any old ambient law under a relabeling
that matches the primitive Gram, even with degenerate unused coordinates. -/
theorem ambientMarginals_coordinateRelabel
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : AmbientMarginals S U E B ν)
    (hC : ∀ a b, primitiveListCovariance S U E B (f a) (f b) =
      primitiveListCovariance S U D A a b) :
    AmbientMarginals S U D A ((ν.map (coordinateRelabel f))) := by
  have H := gaussianCoordinateLaws_relabel ν (primitiveListCovariance S U E B)
    (primitiveCoordinateLaws S U E B ν hν) f
  have hK : (fun a b => primitiveListCovariance S U E B (f a) (f b)) =
      primitiveListCovariance S U D A := funext fun a => funext (hC a)
  rw [hK] at H
  intro J _ _ g
  exact H J g

theorem primitiveListCovariance_coordinateRelabel
    (hD : ∀ n, E (f n) = D n)
    (hA : ∀ n, transportGradeFamilies S (hD n) (B (f n)) = A n)
    (a b : ℕ) :
    primitiveListCovariance S U E B (f a) (f b) =
      primitiveListCovariance S U D A a b := by
  change primitivePairCovariance S U (B (f a)) (B (f b)) =
    primitivePairCovariance S U (A a) (A b)
  rw [← primitivePairCovariance_transport S U _ _ (hD a) (hD b),hA,hA]

#print axioms ambientMarginals_coordinateRelabel
#print axioms primitiveListCovariance_coordinateRelabel
end Green17.SymmetricChaos
