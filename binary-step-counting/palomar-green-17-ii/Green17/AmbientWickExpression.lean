module
public import Green17.WickAlphabetMap

public section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct

/-- A finite expression may choose its own finite alphabet. Index maps need
not be injective, so repeated coordinates are retained. -/
structure AmbientWickExpression where
  J : Type
  [finiteJ : Fintype J]
  [decidableJ : DecidableEq J]
  idx : J → ℕ
  terms : WickLinearCombination J

attribute [instance] AmbientWickExpression.finiteJ AmbientWickExpression.decidableJ

variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

abbrev AmbientMarginals (U : Ultrafilter I) (D : ℕ → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (ν : ProbabilityMeasure (ℕ → ℝ)) : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (f : J → ℕ),
    (ν.map (fun x => toLp 2 (fun j => x (f j))) : Measure (EuclideanSpace ℝ J)) =
      multivariateGaussian 0 (Matrix.of (primitiveListCovariance ιs U (D ∘ f) (fun j => B (f j))))

@[expose] noncomputable def AmbientWickExpression.physical (E : AmbientWickExpression) (D : ℕ → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (i : I) : (ιs i → ℝ) →₂[std (ιs i)] ℝ :=
  canonicalWickLinear ιs (D ∘ E.idx) (fun j => B (E.idx j)) i E.terms

@[expose] noncomputable def AmbientWickExpression.eval (E : AmbientWickExpression) (U : Ultrafilter I)
    (D : ℕ → ℕ) (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (x : ℕ → ℝ) : ℝ :=
  wickLinearEval (primitiveListCovariance ιs U (D ∘ E.idx) (fun j => B (E.idx j))) (fun j => x (E.idx j)) E.terms

variable (U : Ultrafilter I) (D : ℕ → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : AmbientMarginals ιs U D B ν)

include hD hB hν
theorem AmbientWickExpression.exists_L2 (E : AmbientWickExpression) :
    ∃ v : (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ,
      (v : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))] E.eval ιs U D B ∧
      Tendsto (fun i => ‖E.physical ιs D B i‖) (U : Filter I) (𝓝 ‖v‖) :=
  ambient_wickLinear_norm_limit ιs U D hD B hB ν E.idx (hν E.J E.idx) E.terms

theorem AmbientWickExpression.dist_limit (E F : AmbientWickExpression)
    (v w : (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)
    (hv : (v : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))] E.eval ιs U D B)
    (hw : (w : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))] F.eval ιs U D B) :
    Tendsto (fun i => dist (E.physical ιs D B i) (F.physical ιs D B i))
      (U : Filter I) (𝓝 (dist v w)) := by
  let iL : E.J → E.J ⊕ F.J := Sum.inl
  let iR : F.J → E.J ⊕ F.J := Sum.inr
  let a := Sum.elim E.idx F.idx
  let K := primitiveListCovariance ιs U (D ∘ a) (fun j => B (a j))
  have hv' : (v : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))]
      (fun x => wickLinearEval K (fun j => x (a j)) (wickTermsMap iL E.terms)) := by
    filter_upwards [hv] with x hx
    rw [hx,wickLinearEval_map]
    rfl
  have hw' : (w : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))]
      (fun x => wickLinearEval K (fun j => x (a j)) (wickTermsMap iR F.terms)) := by
    filter_upwards [hw] with x hx
    rw [hx,wickLinearEval_map]
    rfl
  have h := ambient_wickLinear_dist_limit ιs U D hD B hB ν a (hν _ a)
    (wickTermsMap iL E.terms) (wickTermsMap iR F.terms) v w hv' hw'
  simp only [canonicalWickLinear_map] at h
  exact h

theorem AmbientWickExpression.phase_tendsto (E : AmbientWickExpression)
    (v : (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)
    (hv : (v : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))] E.eval ιs U D B)
    (t : ℝ) :
    Tendsto (fun i => ∫ x, smoothPhase t (E.physical ιs D B i x) ∂std (ιs i))
      (U : Filter I) (𝓝 (∫ x, smoothPhase t (v x) ∂(ν : Measure (ℕ → ℝ)))) := by
  let f := E.idx
  let K := primitiveListCovariance ιs U (D ∘ f) (fun j => B (f j))
  let g : (ℕ → ℝ) → EuclideanSpace ℝ E.J := fun x => toLp 2 (fun j => x (f j))
  let p (z : EuclideanSpace ℝ E.J) := smoothPhase t (wickLinearEval K z.ofLp E.terms)
  have hg : Continuous g := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)
  have hp0 : Continuous (fun z : EuclideanSpace ℝ E.J => wickLinearEval K z.ofLp E.terms) :=
    continuous_wickLinearEval_comp _ _ (fun _ => by fun_prop) _
  have hp : Continuous p := by unfold p smoothPhase; fun_prop
  have hmap : ((ν : Measure (ℕ → ℝ)).map g) = multivariateGaussian 0 (Matrix.of K) :=
    hν E.J f
  have he : (∫ x, smoothPhase t (v x) ∂(ν : Measure (ℕ → ℝ))) =
      ∫ z, p z ∂multivariateGaussian 0 (Matrix.of K) := by
    calc
      _ = ∫ x, p (g x) ∂(ν : Measure (ℕ → ℝ)) := by
        apply integral_congr_ae
        filter_upwards [hv] with x hx
        exact congrArg (smoothPhase t) hx
      _ = _ := by rw [← integral_map hg.measurable.aemeasurable hp.aestronglyMeasurable, hmap]
  rw [he]
  exact primitiveWickLinear_phase_tendsto ιs U (D ∘ f) (fun j => hD (f j))
    (fun j => B (f j)) (fun j => hB (f j)) E.terms t

#print axioms AmbientWickExpression.phase_tendsto
#print axioms AmbientWickExpression.dist_limit
end Green17.SymmetricChaos
