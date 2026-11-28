module
public import Green17.FiniteWickPhase

public section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct

variable {I J : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

@[expose] noncomputable def canonicalWickLinear (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j))) (i : I) :
    WickLinearCombination J → (ιs i → ℝ) →₂[std (ιs i)] ℝ
  | [] => 0
  | (c,L)::T => c • canonicalListWickL2 D (fun j => ((B j).val i).val.ofLp) L +
      canonicalWickLinear D B i T

theorem primitiveWickLinear_approx (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (T : WickLinearCombination J) :
    ∃ F : (i : I) → (ιs i → ℝ) →₂[std (ιs i)] ℝ,
      UniformlyGraded ιs F ∧
      (∀ i, (F i : (ιs i → ℝ) → ℝ) =ᵐ[std (ιs i)] fun x =>
        wickLinearEval (primitiveListCovariance ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) T) ∧
      Tendsto (fun i => ‖F i - canonicalWickLinear ιs D B i T‖) (U : Filter I) (𝓝 0) := by
  induction T with
  | nil =>
    refine ⟨fun _ => 0, UniformlyGraded.zero ιs, fun i => ?_, ?_⟩
    · filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := std (ιs i))] with x hx
      simpa only [wickLinearEval,List.map_nil,List.sum_nil,Pi.zero_apply] using hx
    · simp only [canonicalWickLinear,sub_self,norm_zero]
      exact tendsto_const_nhds
  | cons t T ih =>
    obtain ⟨c,L⟩ := t
    obtain ⟨F,hF,hfa,hfd⟩ := primitiveWickPolynomial_approx ιs U D hD B hB L
    obtain ⟨G,hG,hga,hgd⟩ := ih
    let V : (i : I) → (ιs i → ℝ) →₂[std (ιs i)] ℝ := fun i => c • F i + G i
    refine ⟨V, UniformlyGraded.add ιs (UniformlyGraded.smul ιs (fun _ => c) hF) hG, fun i => ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add (c • F i) (G i), Lp.coeFn_smul c (F i),hfa i,hga i]
        with x ha hs hf hg
      change V i x = c * covarianceWick (primitiveListCovariance ιs U D B)
        (fun j => chaos ((B j).val i).val.ofLp x) L +
        wickLinearEval (primitiveListCovariance ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) T
      change V i x = _ at ha
      rw [ha]
      change (c • F i) x + G i x = _
      rw [hs]
      change c * F i x + G i x = _
      rw [hf,hg]
    · have hS : Tendsto (fun i => ‖c‖ * ‖F i - canonicalListWickL2 D (fun j => ((B j).val i).val.ofLp) L‖ +
          ‖G i - canonicalWickLinear ιs D B i T‖) (U : Filter I) (𝓝 0) := by
        simpa using (hfd.const_mul ‖c‖).add hgd
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hS
      refine Eventually.of_forall fun i => ?_
      unfold V
      rw [canonicalWickLinear, add_sub_add_comm, ← smul_sub]
      exact (norm_add_le _ _).trans (by rw [norm_smul])

variable [Fintype J] [DecidableEq J]

theorem primitiveWickLinear_phase_tendsto (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (L : WickLinearCombination J) (t : ℝ) :
    Tendsto (fun i => ∫ x, smoothPhase t
      ((canonicalWickLinear ιs D B i L) x) ∂std (ιs i))
      (U : Filter I) (𝓝 (∫ z : EuclideanSpace ℝ J, smoothPhase t
        (wickLinearEval (primitiveListCovariance ιs U D B) z.ofLp L)
        ∂multivariateGaussian 0 (Matrix.of (primitiveListCovariance ιs U D B)))) := by
  let P : EuclideanSpace ℝ J → ℝ := fun z =>
    wickLinearEval (primitiveListCovariance ιs U D B) z.ofLp L
  have hP : Continuous P := continuous_wickLinearEval_comp _ _ (fun j => by fun_prop) _
  have hmain := primitiveVector_phase_tendsto ιs U D hD B hB P hP t
  obtain ⟨F,_,hae,hclose⟩ := primitiveWickLinear_approx ιs U D hD B hB L
  let W (i : I) := canonicalWickLinear ιs D B i L
  let A (i : I) := ∫ x, smoothPhase t (W i x) ∂std (ιs i)
  let C (i : I) := ∫ x : ιs i → ℝ, smoothPhase t (P (primitiveVector ιs D B i x)) ∂std (ιs i)
  have hsmall : Tendsto (fun i => C i - A i) (U : Filter I) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have hb : Tendsto (fun i => ‖t‖ * ‖F i - W i‖) (U : Filter I) (𝓝 0) := by
      simpa using hclose.const_mul ‖t‖
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hb
    refine .of_forall fun i => ?_
    letI : IsProbabilityMeasure (std (ιs i)) := inferInstanceAs
      (IsProbabilityMeasure (Measure.pi (fun _ : ιs i => gaussianReal 0 1)))
    have he : (∫ x, smoothPhase t (F i x) ∂std (ιs i)) = C i := by
      apply integral_congr_ae
      filter_upwards [hae i] with x hx
      exact congrArg (smoothPhase t) hx
    change ‖C i - A i‖ ≤ _
    rw [← he]
    exact norm_integral_smoothPhase_sub_le t (F i) (W i)
  have h := hmain.sub hsmall
  change Tendsto (fun i => C i - (C i - A i)) _ _ at h
  simpa [A, W] using h

#print axioms primitiveWickLinear_phase_tendsto
#print axioms primitiveWickLinear_approx
end Green17.SymmetricChaos
