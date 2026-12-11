module
public import Green17.CountablePrimitiveModel
public import Green17.FiniteWickIsometry
public import Mathlib.Topology.Algebra.MvPolynomial

public section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp MvPolynomial
open scoped BigOperators Topology MatrixOrder
namespace Green17.SymmetricChaos
open HermiteProduct

variable {J : Type*} [Fintype J] [DecidableEq J]

@[expose] noncomputable def gaussianGramMap (S : Matrix J J ℝ) (x : J → ℝ) : EuclideanSpace ℝ J :=
  toLp 2 (fun j => ∑ k, CFC.sqrt S j k*x k)

theorem continuous_gaussianGramMap (S : Matrix J J ℝ) : Continuous (gaussianGramMap S) := by
  unfold gaussianGramMap
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
    continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _))

theorem multivariateGaussian_zero_eq_gram_map (S : Matrix J J ℝ) :
    multivariateGaussian 0 S = (std J).map (gaussianGramMap S) := by
  rw [multivariateGaussian, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x j
  simp [gaussianGramMap, Matrix.mulVec, dotProduct]

variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

/-- Identify the limit of any polynomial test with its expectation in the
single countable ambient model, using one finite coordinate projection. -/
theorem ambient_primitive_polynomial_mean_limit
    (U : Ultrafilter I) (D : ℕ → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (f : J → ℕ)
    (hν : (ν.map (fun x => toLp 2 (fun j => x (f j))) : Measure (EuclideanSpace ℝ J)) =
        multivariateGaussian 0 (Matrix.of (primitiveListCovariance ιs U (D ∘ f) (fun j => B (f j)))))
    (P : MvPolynomial J ℝ) :
    Integrable (fun x : ℕ → ℝ => eval (fun j => x (f j)) P) (ν : Measure (ℕ → ℝ)) ∧
    Tendsto (fun i => ∫ x : ιs i → ℝ, eval (fun j => chaos ((B (f j)).val i).val.ofLp x) P ∂std (ιs i))
      (U : Filter I) (𝓝 (∫ x : ℕ → ℝ, eval (fun j => x (f j)) P ∂(ν : Measure (ℕ → ℝ)))) := by
  let g : (ℕ → ℝ) → EuclideanSpace ℝ J := fun x => toLp 2 (fun j => x (f j))
  let S := Matrix.of (primitiveListCovariance ιs U (D ∘ f) (fun j => B (f j)))
  let p (z : EuclideanSpace ℝ J) := eval z.ofLp P
  have hg : Continuous g := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)
  have hp : Continuous p := by
    have hx (j : J) : Continuous (fun z : EuclideanSpace ℝ J => z.ofLp j) := by fun_prop
    exact (MvPolynomial.continuous_eval P).comp (continuous_pi hx)
  have hmap : (ν : Measure (ℕ → ℝ)).map g = (std J).map (gaussianGramMap S) := by
    change (ν.map g).toMeasure = _
    rw [show (ν.map g).toMeasure = _ from hν, multivariateGaussian_zero_eq_gram_map]
  have h := primitive_polynomial_mean_limit ιs U (D ∘ f) (fun j => hD (f j))
    (fun j => B (f j)) (fun j => hB (f j)) P
  have hmg : AEMeasurable (gaussianGramMap S) (std J) :=
    (continuous_gaussianGramMap S).measurable.aemeasurable
  constructor
  · change Integrable (p ∘ g) (ν : Measure (ℕ → ℝ))
    apply (integrable_map_measure hp.aestronglyMeasurable hg.measurable.aemeasurable).1
    rw [hmap]
    exact (integrable_map_measure hp.aestronglyMeasurable hmg).2 h.2.1
  · have hh : (∫ x : ℕ → ℝ, eval (fun j => x (f j)) P ∂(ν : Measure (ℕ → ℝ))) =
        ∫ x : J → ℝ, eval (fun j => ∑ k, CFC.sqrt S j k * x k) P ∂std J := by
      change (∫ x, p (g x) ∂(ν : Measure (ℕ → ℝ))) = ∫ x, p (gaussianGramMap S x) ∂std J
      rw [← integral_map hg.measurable.aemeasurable hp.aestronglyMeasurable, hmap,
        integral_map hmg hp.aestronglyMeasurable]
    rw [hh]
    exact h.2.2

/-- A finite polynomial translates to an actual L² vector in the common model. -/
theorem ambient_primitive_polynomial_memLp
    (U : Ultrafilter I) (D : ℕ → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (f : J → ℕ)
    (hν : (ν.map (fun x => toLp 2 (fun j => x (f j))) : Measure (EuclideanSpace ℝ J)) =
        multivariateGaussian 0 (Matrix.of (primitiveListCovariance ιs U (D ∘ f) (fun j => B (f j)))))
    (P : MvPolynomial J ℝ) :
    MemLp (fun x : ℕ → ℝ => eval (fun j => x (f j)) P) 2 (ν : Measure (ℕ → ℝ)) := by
  have h := ambient_primitive_polynomial_mean_limit ιs U D hD B hB ν f hν (P^2)
  have hc : Continuous (fun x : ℕ → ℝ => eval (fun j => x (f j)) P) :=
    (MvPolynomial.continuous_eval P).comp (continuous_pi fun _ => continuous_apply _)
  exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
    (by simpa only [map_pow] using h.1)

#print axioms ambient_primitive_polynomial_memLp
theorem ambient_wickLinear_norm_limit
    (U : Ultrafilter I) (D : ℕ → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (f : J → ℕ)
    (hν : (ν.map (fun x => toLp 2 (fun j => x (f j))) : Measure (EuclideanSpace ℝ J)) =
        multivariateGaussian 0 (Matrix.of (primitiveListCovariance ιs U (D ∘ f) (fun j => B (f j)))))
    (T : WickLinearCombination J) :
    let K := primitiveListCovariance ιs U (D ∘ f) (fun j => B (f j))
    ∃ V : (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ,
      (V : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))]
        (fun x => wickLinearEval K (fun j => x (f j)) T) ∧
      Tendsto (fun i => ‖canonicalWickLinear ιs (D ∘ f) (fun j => B (f j)) i T‖)
        (U : Filter I) (𝓝 ‖V‖) := by
  dsimp only
  let K := primitiveListCovariance ιs U (D ∘ f) (fun j => B (f j))
  let S := Matrix.of K
  let P := wickLinearPoly K T
  let F (x : ℕ → ℝ) := eval (fun j => x (f j)) P
  have hF : MemLp F 2 (ν : Measure (ℕ → ℝ)) :=
    ambient_primitive_polynomial_memLp ιs U D hD B hB ν f hν P
  let V := hF.toLp F
  have hV : (V : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))] F := hF.coeFn_toLp
  have hae : (V : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))]
        (fun x => wickLinearEval K (fun j => x (f j)) T) := by
    filter_upwards [hV] with x hx
    exact hx.trans (eval_wickLinearPoly _ _ _)
  refine ⟨V,hae,?_⟩
  have h1 := (ambient_primitive_polynomial_mean_limit ιs U D hD B hB ν f hν (P^2)).2
  have h2 := (primitive_polynomial_mean_limit ιs U (D ∘ f) (fun j => hD (f j))
    (fun j => B (f j)) (fun j => hB (f j)) (P^2)).2.2
  have he := tendsto_nhds_unique h1 h2
  simp only [map_pow, P, eval_wickLinearPoly] at he
  have hs : ‖V‖^2 = ∫ x : ℕ → ℝ, (wickLinearEval K (fun j => x (f j)) T)^2 ∂(ν : Measure (ℕ → ℝ)) := by
    rw [lp2_norm_sq_eq_integral_sq]
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    rw [hx]
  have hn := canonicalWickLinear_norm_limit ιs U (D ∘ f) (fun j => hD (f j))
    (fun j => B (f j)) (fun j => hB (f j)) T
  change Tendsto _ _ (𝓝 (Real.sqrt (∫ x : J → ℝ,
    (wickLinearEval K (fun j => ∑ k, CFC.sqrt S j k*x k) T)^2 ∂std J))) at hn
  rw [← he, ← hs, Real.sqrt_sq (norm_nonneg _)] at hn
  exact hn

#print axioms ambient_wickLinear_norm_limit
#print axioms ambient_primitive_polynomial_mean_limit
end Green17.SymmetricChaos
