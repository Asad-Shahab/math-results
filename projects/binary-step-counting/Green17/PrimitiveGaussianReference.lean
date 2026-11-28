module
public import Green17.PrimitiveCovariancePSD
public import Green17.LinearReferenceMoments
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

public section
open MeasureTheory ProbabilityTheory Filter WithLp Matrix
open scoped BigOperators Topology InnerProductSpace MatrixOrder
namespace Green17.SymmetricChaos
open HermiteProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem multiplicity_degree_one (w : Fin 1 → ι) (a : ι) :
    multiplicity w a = if w 0 = a then 1 else 0 := by
  unfold multiplicity
  by_cases h : w 0 = a
  · rw [ite_eq_left h]
    letI : Unique {i : Fin 1 // w i = a} := ⟨⟨⟨0,h⟩⟩, fun _ => Subsingleton.elim _ _⟩
    exact Fintype.card_unique
  · rw [ite_eq_right h]
    letI : IsEmpty {i : Fin 1 // w i = a} :=
      ⟨fun i => h ((congrArg w (Subsingleton.elim i.val 0)).symm.trans i.property)⟩
    exact Fintype.card_eq_zero

theorem raw_degree_one (w : Fin 1 → ι) (x : ι → ℝ) :
    raw (multiplicity w) x = x (w 0) := by
  classical
  unfold raw
  rw [Finset.prod_eq_single (w 0)]
  · rw [multiplicity_degree_one, ite_eq_left rfl]
    simp [HermiteGaussian.H, Polynomial.hermite_one]
  · intro b _ hb
    rw [multiplicity_degree_one, ite_eq_right (Ne.symm hb)]
    simp [HermiteGaussian.H, Polynomial.hermite_zero]
  · simp

theorem chaos_linear_dot (A : (Fin 1 → ι) → ℝ) (x : ι → ℝ) :
    chaos A x = ∑ a, A (fun _ => a) * x a := by
  unfold chaos
  simp_rw [raw_degree_one]
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι)
  intro w
  have h : (fun (_ : Fin 1) => w 0) = w := by
    funext i
    exact congrArg w (Subsingleton.elim _ _)
  rw [show (Equiv.funUnique (Fin 1) ι) w = w 0 from rfl, h]

/-- A symmetric positive covariance admits exact degree-one reference arrays
over a fixed standard Gaussian space, also in the singular case. -/
theorem covariance_reference_gram (S : Matrix ι ι ℝ) (hS : S.PosSemidef)
    (a b : ι) :
    (∑ w : Fin 1 → ι, CFC.sqrt S a (w 0) * CFC.sqrt S b (w 0)) = S a b := by
  have hs : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg S).isSelfAdjoint
  have hsq := CFC.sqrt_mul_sqrt_self S hS.nonneg
  calc
    _ = ∑ k, CFC.sqrt S a k * CFC.sqrt S b k :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ (fun _ => rfl)
    _ = (CFC.sqrt S * (CFC.sqrt S)ᵀ) a b := by rw [Matrix.mul_apply]; rfl
    _ = _ := by rw [hs,hsq]

variable {I J : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
variable [Fintype J] [DecidableEq J]

/-- Finite joint moments of represented primitive chaoses converge to the
moments of an actual common linear Gaussian family, with the correct covariance. -/
theorem primitive_moments_gaussian_reference
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (L : List J) :
    let S := Matrix.of (primitiveListCovariance ιs U D B)
    Tendsto (fun i => ∫ x : ιs i → ℝ, (L.map (fun j => chaos ((B j).val i).val.ofLp x)).prod
        ∂std (ιs i)) (U : Filter I)
      (𝓝 (∫ x : J → ℝ, (L.map (fun j => ∑ k, CFC.sqrt S j k * x k)).prod ∂std J)) := by
  dsimp only
  let S := Matrix.of (primitiveListCovariance ιs U D B)
  have hS := primitive_covariance_posSemidef ιs U D B
  let A (j : J) (w : Fin 1 → J) := CFC.sqrt S j (w 0)
  have h := linear_reference_moment A L
  have hK : (fun a b => ∑ w, A a w * A b w) = primitiveListCovariance ιs U D B := by
    funext a b
    exact covariance_reference_gram S hS a b
  rw [hK] at h
  have he :
      (fun x : J → ℝ => (L.map (fun j => chaos (A j) x)).prod) =
      fun x => (L.map (fun j => ∑ k, CFC.sqrt S j k*x k)).prod := by
    funext x
    have hv : (fun j => chaos (A j) x) = fun j => ∑ k, CFC.sqrt S j k*x k := by
      funext j
      exact chaos_linear_dot (A j) x
    rw [hv]
  have h' := primitive_monomial_mean_limit ιs U D hD B hB L
  rw [← h, he] at h'
  exact h'

#print axioms primitive_moments_gaussian_reference
end Green17.SymmetricChaos
