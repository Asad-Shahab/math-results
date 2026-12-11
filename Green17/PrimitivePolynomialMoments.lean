module
public import Green17.WickPolynomialAlgebra
public import Green17.PrimitiveProjectionMoments

public section
open MeasureTheory Filter MvPolynomial Matrix
open scoped BigOperators Topology MatrixOrder
namespace Green17.SymmetricChaos
open HermiteProduct

variable {I J : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
variable [Fintype J] [DecidableEq J]

/-- Unlike weak convergence alone, these tests may grow arbitrarily fast
polynomially. In particular squared Wick polynomials are legitimate tests. -/
theorem primitive_polynomial_mean_limit
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (P : MvPolynomial J ℝ) :
    let q (i : I) (x : ιs i → ℝ) (j : J) := chaos ((B j).val i).val.ofLp x
    let S := Matrix.of (primitiveListCovariance ιs U D B)
    let z (x : J → ℝ) (j : J) := ∑ k, CFC.sqrt S j k * x k
    (∀ i, Integrable (fun x => eval (q i x) P) (std (ιs i))) ∧
    Integrable (fun x => eval (z x) P) (std J) ∧
    Tendsto (fun i => ∫ x, eval (q i x) P ∂std (ιs i)) (U : Filter I)
      (𝓝 (∫ x, eval (z x) P ∂std J)) := by
  dsimp only
  let q (i : I) (x : ιs i → ℝ) (j : J) := chaos ((B j).val i).val.ofLp x
  let S := Matrix.of (primitiveListCovariance ιs U D B)
  let z (x : J → ℝ) (j : J) := ∑ k, CFC.sqrt S j k * x k
  change (∀ i, Integrable (fun x => eval (q i x) P) (std (ιs i))) ∧
    Integrable (fun x => eval (z x) P) (std J) ∧
    Tendsto (fun i => ∫ x, eval (q i x) P ∂std (ιs i)) (U : Filter I)
      (𝓝 (∫ x, eval (z x) P ∂std J))
  induction P using MvPolynomial.induction_on' with
  | monomial v c =>
    obtain ⟨L,hL⟩ := monomial_exists_word v c
    simp_rw [hL]
    refine ⟨fun i => (primitive_monomial_integrable ιs U D hD B hB L i).const_mul c,
      (linear_gaussian_monomial_integrable (CFC.sqrt S) L).const_mul c, ?_⟩
    simp_rw [integral_const_mul]
    exact (primitive_moments_gaussian_reference ιs U D hD B hB L).const_mul c
  | add P Q hP hQ =>
    simp only [map_add]
    refine ⟨fun i => (hP.1 i).add (hQ.1 i), hP.2.1.add hQ.2.1, ?_⟩
    have hi (i : I) := integral_add (hP.1 i) (hQ.1 i)
    simp_rw [hi, integral_add hP.2.1 hQ.2.1]
    exact hP.2.2.add hQ.2.2

#print axioms primitive_polynomial_mean_limit
end Green17.SymmetricChaos
