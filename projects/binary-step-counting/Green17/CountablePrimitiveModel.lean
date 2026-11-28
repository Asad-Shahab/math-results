module
public import Green17.CountableGaussianTightness

public section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct

variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

@[expose] noncomputable def countablePrimitiveProbability
    (D : ℕ → ℕ) (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (i : I) : ProbabilityMeasure (ℕ → ℝ) := by
  letI : IsProbabilityMeasure (std (ιs i)) := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi (fun _ : ιs i => gaussianReal 0 1)))
  let p : ProbabilityMeasure (ιs i → ℝ) := ⟨std (ιs i),inferInstance⟩
  exact p.map (fun x j => chaos ((B j).val i).val.ofLp x)

theorem countablePrimitiveProbability_coord_tight
    (D : ℕ → ℕ) (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (j : ℕ) :
    IsTightMeasureSet (Set.range fun i =>
      (countablePrimitiveProbability ιs D B i : Measure (ℕ → ℝ)).map fun x => x j) := by
  let μ (i : I) := (std (ιs i)).map (chaos ((B j).val i).val.ofLp)
  have he (i : I) : (countablePrimitiveProbability ιs D B i : Measure (ℕ → ℝ)).map
      (fun x => x j) = μ i := by
    change ((std (ιs i)).map (fun x k => chaos ((B k).val i).val.ofLp x)).map _ = _
    rw [Measure.map_map (measurable_pi_apply _) (Measurable.of_eval (fun k => (continuous_chaos _).measurable))]
    rfl
  simp_rw [he]
  letI (i : I) : IsProbabilityMeasure (μ i) :=
    letI : IsProbabilityMeasure (std (ιs i)) := inferInstanceAs
      (IsProbabilityMeasure (Measure.pi (fun _ : ιs i => gaussianReal 0 1)))
    (Measure.isProbabilityMeasure_map_iff (continuous_chaos _).measurable.aemeasurable).2 inferInstance
  obtain ⟨R,hR⟩ := (B j).property
  refine isTightMeasureSet_of_uniformSecondMoment μ ((D j).factorial * max R 0 ^ 2) (by positivity) fun i => ?_
  let Y := chaos ((B j).val i).val.ofLp
  have hm := (continuous_chaos ((B j).val i).val.ofLp).measurable.aemeasurable (μ := std (ιs i))
  change Integrable (fun z : ℝ => ‖z‖^2) ((std (ιs i)).map Y) ∧ _
  constructor
  · apply (integrable_map_measure (by fun_prop) hm).2
    simpa [Function.comp_def,Real.norm_eq_abs,sq_abs,pow_two] using
      integrable_chaos_mul ((B j).val i).val.ofLp ((B j).val i).val.ofLp
  · change (∫ z : ℝ, ‖z‖^2 ∂(std (ιs i)).map Y) ≤ _
    rw [integral_map hm (by fun_prop)]
    simp only [Real.norm_eq_abs,sq_abs]
    simp only [pow_two]
    refine (integral_chaos_sq_le _).trans ?_
    rw [wordNorm_eq_toLp_norm]
    have hb : ‖toLp 2 ((B j).val i).val.ofLp‖ ≤ max R 0 := (hR i).trans (le_max_left _ _)
    gcongr
    simpa only [pow_two] using pow_le_pow_left₀ (norm_nonneg _) hb 2

/-- One probability measure carries every finite Gaussian primitive marginal,
including overlapping coordinate lists. -/
theorem exists_countable_primitive_model (U : Ultrafilter I)
    (D : ℕ → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ) :
    ∃ ν : ProbabilityMeasure (ℕ → ℝ),
      Tendsto (countablePrimitiveProbability ιs D B) (U : Filter I) (𝓝 ν) ∧
      ∀ (J : Type) [Fintype J] [DecidableEq J] (f : J → ℕ),
        (ν.map (fun x => toLp 2 (fun j => x (f j))) : Measure (EuclideanSpace ℝ J)) =
        multivariateGaussian 0 (Matrix.of (primitiveListCovariance ιs U (D ∘ f) (fun j => B (f j)))) := by
  obtain ⟨ν,hν⟩ := exists_countable_real_probability_limit U
    (countablePrimitiveProbability ιs D B) (countablePrimitiveProbability_coord_tight ιs D B)
  refine ⟨ν,hν,?_⟩
  intro J _ _ f
  let g : (ℕ → ℝ) → EuclideanSpace ℝ J := fun x => toLp 2 (fun j => x (f j))
  have hg : Continuous g := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => continuous_apply _)
  have hgν := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν hg
  have he (i : I) : (countablePrimitiveProbability ιs D B i).map g =
      primitiveVectorProbability ιs (D ∘ f) (fun j => B (f j)) i := by
    apply Subtype.ext
    change ((std (ιs i)).map (fun x k => chaos ((B k).val i).val.ofLp x)).map g = _
    rw [Measure.map_map hg.measurable (Measurable.of_eval (fun k => (continuous_chaos _).measurable))]
    rfl
  simp_rw [he] at hgν
  exact congrArg (fun m : ProbabilityMeasure (EuclideanSpace ℝ J) => m.toMeasure)
    (tendsto_nhds_unique hgν
      (primitiveVectorProbability_tendsto ιs U (D ∘ f) (fun j => hD (f j)) _ (fun j => hB (f j))))

#print axioms exists_countable_primitive_model
end Green17.SymmetricChaos
