module
public import Green17.JointPrimitiveModel

public section
open MeasureTheory ProbabilityTheory WithLp Filter
open scoped BigOperators Topology RealInnerProductSpace
namespace Green17.SymmetricChaos

variable {J Ω : Type*} [Fintype J] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

@[expose] noncomputable def lpVector (F : J → Ω →₂[μ] ℝ) (x : Ω) : EuclideanSpace ℝ J :=
  toLp 2 (fun j => F j x)

theorem aemeasurable_lpVector (F : J → Ω →₂[μ] ℝ) : AEMeasurable (lpVector F) μ :=
  (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
    (AEMeasurable.of_eval (fun j => (Lp.aestronglyMeasurable (F j)).aemeasurable))

@[expose] noncomputable def lpVectorProbability (F : J → Ω →₂[μ] ℝ) : ProbabilityMeasure (EuclideanSpace ℝ J) :=
  ⟨μ.map (lpVector F), (Measure.isProbabilityMeasure_map_iff (aemeasurable_lpVector F)).2 inferInstance⟩

theorem lpVectorProbability_charFun (F : J → Ω →₂[μ] ℝ) (t : EuclideanSpace ℝ J) :
    charFun (lpVectorProbability F : Measure (EuclideanSpace ℝ J)) t =
      ∫ x, smoothPhase 1 ((∑ j, t.ofLp j • F j) x) ∂μ := by
  unfold lpVectorProbability
  rw [charFun_apply]
  change (∫ z, Complex.exp (Complex.ofReal (inner ℝ z t) * Complex.I) ∂μ.map (lpVector F)) = _
  rw [integral_map (aemeasurable_lpVector F) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => t.ofLp j • F j),
    (eventually_all_finset (l := ae μ) (Finset.univ : Finset J)).mpr
      (fun j _ => Lp.coeFn_smul (t.ofLp j) (F j))] with x hsum hsmul
  rw [hsum]
  simp only [Finset.sum_apply] at *
  have h (j : J) : (t.ofLp j • F j) x = t.ofLp j * F j x := hsmul j (Finset.mem_univ _)
  simp [h,lpVector,PiLp.inner_apply,smoothPhase,mul_comm]

theorem lpVectorProbability_secondMoment (F : J → Ω →₂[μ] ℝ) :
    Integrable (fun z : EuclideanSpace ℝ J => ‖z‖^2) (lpVectorProbability F : Measure (EuclideanSpace ℝ J)) ∧
    (∫ z : EuclideanSpace ℝ J, ‖z‖^2 ∂(lpVectorProbability F : Measure (EuclideanSpace ℝ J))) =
      ∑ j, ‖F j‖^2 := by
  have h (x : Ω) : ‖lpVector F x‖^2 = ∑ j, (F j x)^2 := EuclideanSpace.real_norm_sq_eq _
  have hi (j : J) : Integrable (fun x => (F j x)^2) μ :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (F j))).1 (Lp.memLp (F j))
  unfold lpVectorProbability
  constructor
  · change Integrable (fun z : EuclideanSpace ℝ J => ‖z‖^2) (μ.map (lpVector F))
    apply (integrable_map_measure (by fun_prop) (aemeasurable_lpVector F)).2
    change Integrable (fun x => ‖lpVector F x‖^2) μ
    simp_rw [h]
    exact integrable_finsetSum _ (fun j _ => hi j)
  · change (∫ z, ‖z‖^2 ∂μ.map (lpVector F)) = _
    rw [integral_map (aemeasurable_lpVector F) (by fun_prop)]
    simp_rw [h]
    rw [integral_finsetSum _ (fun j _ => hi j)]
    simp only [lp2_norm_sq_eq_integral_sq]

#print axioms lpVectorProbability_secondMoment
end Green17.SymmetricChaos
