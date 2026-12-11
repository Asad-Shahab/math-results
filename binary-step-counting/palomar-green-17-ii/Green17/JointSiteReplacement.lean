module
public import Green17.JointHybridLaw
public import Green17.ConditionalHybrid

public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace Green17.PhaseHaar
open Green17

abbrev PhaseScoreIndex := Fin 3 × Fin 2

@[expose] noncomputable def jointSiteScore (b : Bool) (e : PhaseScoreIndex)
    (x : JointHybridBlock b) : ℝ :=
  roleHybridSiteMode b (e.2.succ) (jointHybridRole b e.1 x)

theorem jointSiteScore_true (e : PhaseScoreIndex) (x : JointHybridBlock true) :
    jointSiteScore true e x = ternaryGaussianScore e.1 e.2 x := by
  rcases e with ⟨j,k⟩
  fin_cases k <;>
    simp [jointSiteScore, roleHybridSiteMode, jointHybridRole, gaussianPairMode,
      ternaryGaussianScore, MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo,
      piFinTwoEquiv]

theorem jointSiteScore_memLp (b : Bool) (e : PhaseScoreIndex) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (jointSiteScore b e) p (jointHybridBlockMeasure b) := by
  cases b
  · letI := jointHybridBlockProbability false
    have hm : Measurable (jointSiteScore false e) := measurable_of_finite _
    refine MemLp.of_bound hm.aestronglyMeasurable (∑ x, ‖jointSiteScore false e x‖) ?_
    exact Filter.Eventually.of_forall fun x =>
      Finset.single_le_sum (fun y _ => norm_nonneg (jointSiteScore false e y)) (Finset.mem_univ x)
  · have hh : jointSiteScore true e =
        fun x => ⟪WithLp.toLp 2 (fun a => ternaryRoleGaussianMatrix e.1 a e.2),x⟫ :=
      funext (fun x => (jointSiteScore_true e x).trans (ternaryGaussianScore_eq_inner _ _ _))
    rw [hh]
    exact MemLp.continuousLinearMap_comp
      (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)) p hp)
      (innerSL ℝ (WithLp.toLp 2 (fun a => ternaryRoleGaussianMatrix e.1 a e.2)))

theorem jointSiteScore_mean (b : Bool) (e : PhaseScoreIndex) :
    (∫ x, jointSiteScore b e x ∂jointHybridBlockMeasure b) = 0 := by
  cases b
  · change (∫ x : ternaryPhaseSupport, ternaryNoiseScore e.2.succ (x.val e.1)
        ∂(ternaryPhaseProbability : Measure ternaryPhaseSupport)) = _
    rw [integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul]
    exact ternaryRoleGaussian_discrete_mean e.1 e.2
  · simp_rw [jointSiteScore_true]
    exact ternaryGaussianScore_mean e.1 e.2

theorem jointSiteScore_second_match (e f : PhaseScoreIndex) :
    (∫ x, jointSiteScore false e x * jointSiteScore false f x ∂jointHybridBlockMeasure false) =
      ∫ x, jointSiteScore true e x * jointSiteScore true f x ∂jointHybridBlockMeasure true := by
  change (∫ x : ternaryPhaseSupport,
      ternaryNoiseScore e.2.succ (x.val e.1) * ternaryNoiseScore f.2.succ (x.val f.1)
      ∂(ternaryPhaseProbability : Measure ternaryPhaseSupport)) = _
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul, jointSiteScore_true]
  exact (ternaryGaussianScore_second e.1 f.1 e.2 f.2).symm

@[expose] noncomputable def jointSiteLinear (b : Bool) (a : PhaseScoreIndex → ℝ)
    (x : JointHybridBlock b) : ℝ := ∑ e, a e * jointSiteScore b e x

theorem jointSiteLinear_memLp (b : Bool) (a : PhaseScoreIndex → ℝ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (jointSiteLinear b a) p (jointHybridBlockMeasure b) := by
  have h := memLp_finsetSum' Finset.univ
    (fun e _ => (jointSiteScore_memLp b e p hp).const_mul (a e))
  have he : (∑ e : PhaseScoreIndex, fun x : JointHybridBlock b => a e * jointSiteScore b e x) =
    jointSiteLinear b a := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [← he]
  exact h

theorem jointSiteLinear_moments (a : PhaseScoreIndex → ℝ) :
    ((∫ x, jointSiteLinear false a x ∂jointHybridBlockMeasure false) =
      ∫ x, jointSiteLinear true a x ∂jointHybridBlockMeasure true) ∧
    ((∫ x, (jointSiteLinear false a x)^2 ∂jointHybridBlockMeasure false) =
      ∫ x, (jointSiteLinear true a x)^2 ∂jointHybridBlockMeasure true) := by
  apply linear_score_moments_match
  · intro e
    exact memLp_one_iff_integrable.1 (jointSiteScore_memLp false e 1 (by simp))
  · intro e
    exact memLp_one_iff_integrable.1 (jointSiteScore_memLp true e 1 (by simp))
  · intro e f
    exact (jointSiteScore_memLp false e 2 (by simp)).integrable_mul (jointSiteScore_memLp false f 2 (by simp))
  · intro e f
    exact (jointSiteScore_memLp true e 2 (by simp)).integrable_mul (jointSiteScore_memLp true f 2 (by simp))
  · intro e
    rw [jointSiteScore_mean, jointSiteScore_mean]
  · exact jointSiteScore_second_match

/-- One genuine ternary-to-Gaussian block replacement, with matching all
cross-role second moments. -/
theorem jointSite_phase_replace (A : ℝ) (a : PhaseScoreIndex → ℝ) :
    ‖(∫ x, smoothPhase 1 (A + jointSiteLinear false a x) ∂jointHybridBlockMeasure false) -
      ∫ x, smoothPhase 1 (A + jointSiteLinear true a x) ∂jointHybridBlockMeasure true‖ ≤
      4 * ((∫ x, |jointSiteLinear false a x|^3 ∂jointHybridBlockMeasure false) +
      ∫ x, |jointSiteLinear true a x|^3 ∂jointHybridBlockMeasure true) := by
  letI := jointHybridBlockProbability false
  letI := jointHybridBlockProbability true
  obtain ⟨h₁,h₂⟩ := jointSiteLinear_moments a
  apply scalar_hybrid_replacement A _ _ _ _ _ _ _ _ h₁ h₂
  · exact memLp_one_iff_integrable.1 (jointSiteLinear_memLp false a 1 (by simp))
  · exact memLp_one_iff_integrable.1 (jointSiteLinear_memLp true a 1 (by simp))
  · exact (jointSiteLinear_memLp false a 2 (by simp)).integrable_sq
  · exact (jointSiteLinear_memLp true a 2 (by simp)).integrable_sq
  · simpa only [Real.norm_eq_abs] using (jointSiteLinear_memLp false a 3 (by simp)).integrable_norm_pow'
  · simpa only [Real.norm_eq_abs] using (jointSiteLinear_memLp true a 3 (by simp)).integrable_norm_pow'

#print axioms jointSite_phase_replace
end Green17.PhaseHaar
