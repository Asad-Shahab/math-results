module
public import Green17.PrimitiveVectorLaw
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Analysis.Fourier.BoundedContinuousFunctionChar

public section
set_option maxHeartbeats 1600000
open MeasureTheory ProbabilityTheory Filter Matrix WithLp BoundedContinuousFunction Real
open scoped BigOperators Topology RealInnerProductSpace ENNReal
namespace Green17.SymmetricChaos
open HermiteProduct

variable {I J : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
variable [Fintype J] [DecidableEq J]

theorem primitiveVectorLaw_secondMoment_bound (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : I,
      Integrable (fun z : EuclideanSpace ℝ J => ‖z‖ ^ 2) (primitiveVectorLaw ιs D B i) ∧
      (∫ z : EuclideanSpace ℝ J, ‖z‖ ^ 2 ∂primitiveVectorLaw ιs D B i) ≤ C := by
  classical
  choose R hR using fun j => (B j).property
  let C j := ((D j).factorial : ℝ) * max (R j) 0 ^ 2
  refine ⟨∑ j, C j, Finset.sum_nonneg (fun j _ => by dsimp [C]; positivity), fun i => ?_⟩
  let v := primitiveVector ιs D B i
  have hv := continuous_primitiveVector ιs D B i
  have hfun : (fun x => ‖v x‖ ^ 2) = fun x : ιs i → ℝ =>
      ∑ j, chaos ((B j).val i).val.ofLp x * chaos ((B j).val i).val.ofLp x := by
    funext x
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    change chaos ((B j).val i).val.ofLp x ^ 2 = _
    ring
  have hi j := integrable_chaos_mul ((B j).val i).val.ofLp ((B j).val i).val.ofLp
  have hm : AEMeasurable v (std (ιs i)) := hv.measurable.aemeasurable
  change Integrable _ ((std (ιs i)).map v) ∧ (∫ z, ‖z‖ ^ 2 ∂(std (ιs i)).map v) ≤ _
  constructor
  · apply (integrable_map_measure (by fun_prop) hm).2
    change Integrable (fun x => ‖v x‖ ^ 2) _
    rw [hfun]
    exact integrable_finsetSum _ (fun j _ => hi j)
  · rw [integral_map hm (by fun_prop), hfun, integral_finsetSum _ (fun j _ => hi j)]
    refine Finset.sum_le_sum fun j _ => (integral_chaos_sq_le _).trans ?_
    have hnorm : wordNorm ((B j).val i).val.ofLp = ‖(B j).val i‖ := by
      change _ = ‖((B j).val i).val‖
      simpa using wordNorm_eq_toLp_norm ((B j).val i).val.ofLp
    rw [hnorm]
    dsimp [C]
    gcongr
    exact (hR j i).trans (le_max_left _ _)

theorem isTightMeasureSet_of_uniformSecondMoment
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : I → Measure E) [∀ i, IsFiniteMeasure (μ i)]
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i, Integrable (fun z => ‖z‖ ^ 2) (μ i) ∧ (∫ z, ‖z‖ ^ 2 ∂μ i) ≤ C) :
    IsTightMeasureSet (Set.range μ) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  by_cases he : ε = ⊤
  · exact ⟨∅, isCompact_empty, by simp [he]⟩
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' he
  let R := 1 + C / ε.toReal
  have hR : 0 < R := by dsimp [R]; positivity
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [div_nonneg hC hεr.le]
  have hRε : C ≤ R ^ 2 * ε.toReal := by
    have hq : C / ε.toReal ≤ R := by dsimp [R]; linarith
    have hm := (div_le_iff₀ hεr).mp hq
    exact hm.trans (mul_le_mul_of_nonneg_right (by nlinarith) hεr.le)
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, ?_⟩
  rintro _ ⟨i,rfl⟩
  have hs : (Metric.closedBall (0:E) R)ᶜ ⊆ {z : E | R ^ 2 ≤ ‖z‖ ^ 2} := by
    intro z hz
    have hz' : R < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    exact (pow_le_pow_left₀ hR.le hz'.le 2)
  refine (measure_mono hs).trans ?_
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) he]
  have hm := (mul_meas_ge_le_integral_of_nonneg (μ := μ i)
    (Eventually.of_forall fun z => sq_nonneg ‖z‖) (h i).1 (R ^ 2)).trans (h i).2
  change R ^ 2 * ((μ i) {z : E | R ^ 2 ≤ ‖z‖ ^ 2}).toReal ≤ C at hm
  exact le_of_mul_le_mul_left (hm.trans hRε) (sq_pos_of_pos hR)

@[expose] noncomputable def primitiveVectorProbability (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (i : I) : ProbabilityMeasure (EuclideanSpace ℝ J) :=
  ⟨primitiveVectorLaw ιs D B i, inferInstance⟩

theorem euclideanWeak_of_tight_of_charFun {F : Filter I}
    {μ : I → ProbabilityMeasure (EuclideanSpace ℝ J)}
    {ν : ProbabilityMeasure (EuclideanSpace ℝ J)}
    (ht : IsTightMeasureSet (Set.range fun i => (μ i : Measure (EuclideanSpace ℝ J))))
    (hc : ∀ t : EuclideanSpace ℝ J,
      Tendsto (fun i => charFun (μ i : Measure (EuclideanSpace ℝ J)) t) F
        (𝓝 (charFun (ν : Measure (EuclideanSpace ℝ J)) t))) :
    Tendsto μ F (𝓝 ν) := by
  refine ProbabilityMeasure.tendsto_of_tight_of_separatesPoints (𝕜 := ℂ) ht
    (A := charPoly continuous_probChar (L := innerₗ (EuclideanSpace ℝ J)) continuous_inner) ?_ ?_
  · refine separatesPoints_charPoly continuous_probChar probChar_ne_one _ ?_
    exact fun v hv => DFunLike.ne_iff.mpr ⟨v, inner_self_ne_zero.mpr hv⟩
  · exact fun _ => ProbabilityMeasure.tendsto_charPoly_of_tendsto_charFun hc

/-- Weak convergence of the full finite vector of primitive Gaussian chaoses, not just
of any single projection. The index and ultrafilter are arbitrary. -/
theorem primitiveVectorProbability_tendsto
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ) :
    Tendsto (primitiveVectorProbability ιs D B) (U : Filter I)
      (𝓝 (⟨multivariateGaussian 0 (Matrix.of (primitiveListCovariance ιs U D B)), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ J))) := by
  obtain ⟨C,hC,h⟩ := primitiveVectorLaw_secondMoment_bound ιs D B
  have ht := isTightMeasureSet_of_uniformSecondMoment (primitiveVectorLaw ιs D B) C hC h
  refine euclideanWeak_of_tight_of_charFun (μ := primitiveVectorProbability ιs D B) ?_ ?_
  · exact ht
  · intro t
    exact primitiveVectorLaw_charFun_tendsto ιs U D hD B hB t

/-- Continuous nonlinear tests of the primitives converge, including a phase of
any polynomial of them. No assumption on the degree or moments of the test. -/
theorem primitiveVector_phase_tendsto
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (P : EuclideanSpace ℝ J → ℝ) (hP : Continuous P) (t : ℝ) :
    Tendsto (fun i => ∫ x : ιs i → ℝ, smoothPhase t (P (primitiveVector ιs D B i x)) ∂std (ιs i))
      (U : Filter I)
      (𝓝 (∫ z, smoothPhase t (P z) ∂multivariateGaussian 0 (Matrix.of (primitiveListCovariance ιs U D B)))) := by
  have hc : Continuous (fun z => smoothPhase t (P z)) := by unfold smoothPhase; fun_prop
  let g : EuclideanSpace ℝ J →ᵇ ℂ := BoundedContinuousFunction.mkOfBound
    ⟨_,hc⟩ 2 (fun x y => by
      rw [dist_eq_norm]
      refine (norm_sub_le _ _).trans ?_
      change ‖smoothPhase t (P x)‖ + ‖smoothPhase t (P y)‖ ≤ 2
      norm_num [smoothPhase_norm])
  have hw := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (primitiveVectorProbability_tendsto ιs U D hD B hB) g
  change Tendsto (fun i => ∫ z, smoothPhase t (P z) ∂primitiveVectorLaw ιs D B i)
    (U : Filter I) _ at hw
  have he (i : I) : (∫ z, smoothPhase t (P z) ∂primitiveVectorLaw ιs D B i) =
      ∫ x : ιs i → ℝ, smoothPhase t (P (primitiveVector ιs D B i x)) ∂std (ιs i) := by
    rw [primitiveVectorLaw, integral_map
      (continuous_primitiveVector ιs D B i).measurable.aemeasurable hc.aestronglyMeasurable]
  simpa only [he, g, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk,
    ProbabilityMeasure.coe_mk] using hw

#print axioms primitiveVector_phase_tendsto
#print axioms primitiveVectorProbability_tendsto
end Green17.SymmetricChaos
