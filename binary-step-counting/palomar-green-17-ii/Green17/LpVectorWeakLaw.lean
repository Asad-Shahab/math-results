module
public import Green17.PrimitiveWeakLimit
public import Green17.FiniteWickIsometry

public section
open Filter MeasureTheory ProbabilityTheory WithLp
open scoped Topology BigOperators RealInnerProductSpace
namespace Green17.SymmetricChaos
open Green17

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (x : J → Ω →₂[μ] ℝ)

@[expose] noncomputable def lpVectorRead (ω : Ω) : EuclideanSpace ℝ J :=
  toLp 2 (fun j => x j ω)

theorem aemeasurable_lpVectorRead : AEMeasurable (lpVectorRead μ x) μ :=
  ((PiLp.continuous_toLp 2 _).measurable).comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun j => (Lp.memLp (x j)).aestronglyMeasurable.aemeasurable)

@[expose] noncomputable def lpVectorLaw : ProbabilityMeasure (EuclideanSpace ℝ J) :=
  ⟨μ.map (lpVectorRead μ x),
    (Measure.isProbabilityMeasure_map_iff (aemeasurable_lpVectorRead μ x)).mpr inferInstance⟩

theorem lpVectorLaw_second :
    Integrable (fun z => ‖z‖^2) (lpVectorLaw μ x : Measure (EuclideanSpace ℝ J)) ∧
    (∫ z, ‖z‖ ^ 2 ∂(lpVectorLaw μ x : Measure (EuclideanSpace ℝ J))) = ∑ j, ‖x j‖^2 := by
  have hfun : (fun ω => ‖lpVectorRead μ x ω‖ ^ 2) = fun ω => ∑ j, (x j ω)^2 := by
    funext ω
    rw [PiLp.norm_sq_eq_of_L2]
    simp [lpVectorRead, Real.norm_eq_abs, sq_abs]
  have hi j := (memLp_two_iff_integrable_sq (Lp.memLp (x j)).aestronglyMeasurable).mp (Lp.memLp (x j))
  change Integrable _ (μ.map (lpVectorRead μ x)) ∧
      (∫ z, ‖z‖ ^ 2 ∂μ.map (lpVectorRead μ x)) = _
  constructor
  · apply (integrable_map_measure (by fun_prop) (aemeasurable_lpVectorRead μ x)).2
    change Integrable (fun ω => ‖lpVectorRead μ x ω‖^2) μ
    rw [hfun]
    exact integrable_finsetSum _ (fun j _ => hi j)
  · rw [integral_map (aemeasurable_lpVectorRead μ x) (by fun_prop),hfun,
      integral_finsetSum _ (fun j _ => hi j)]
    exact Finset.sum_congr rfl (fun j _ => (lp2_norm_sq_eq_integral_sq (x j)).symm)

theorem lpVectorLaw_charFun (t : EuclideanSpace ℝ J) :
    charFun (lpVectorLaw μ x : Measure (EuclideanSpace ℝ J)) t =
      ∫ ω, smoothPhase 1 ((∑ j, (t j) • x j) ω) ∂μ := by
  change charFun (μ.map (lpVectorRead μ x)) t = _
  rw [charFun_apply,integral_map (aemeasurable_lpVectorRead μ x) (by fun_prop)]
  apply integral_congr_ae
  have he := (Lp.coeFn_finsetSum Finset.univ (fun j => (t j) • x j)).trans
    (eventuallyEq_sum (fun j _ => Lp.coeFn_smul (t j) (x j)))
  filter_upwards [he] with ω hw
  rw [hw]
  simp only [lpVectorRead,PiLp.inner_apply,Real.inner_apply,smoothPhase,Complex.ofReal_one,one_mul]
  congr 2
  apply congrArg Complex.ofReal
  simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul,mul_comm]

/-- Countable coefficient completions supply actual weak limits for each
finite source vector. Only uniform squared coefficient budgets are needed. -/
theorem lpVectorLaw_tendsto {I Ω₀ : Type*} [MeasurableSpace Ω₀]
    {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)] (U : Filter I)
    (ν : ∀ i, ProbabilityMeasure (Ω i)) (ν₀ : ProbabilityMeasure Ω₀)
    (f : ∀ i, J → Ω i →₂[(ν i : Measure (Ω i))] ℝ)
    (g : J → Ω₀ →₂[(ν₀ : Measure Ω₀)] ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hBudget : ∀ i, (∑ j, ‖f i j‖^2) ≤ B)
    (hP : ∀ c : J → ℝ, Tendsto
      (fun i => ∫ x, smoothPhase 1 ((∑ j, c j • f i j) x) ∂(ν i : Measure (Ω i))) U
        (𝓝 (∫ x, smoothPhase 1 ((∑ j, c j • g j) x) ∂(ν₀ : Measure Ω₀)))) :
    Tendsto (fun i => lpVectorLaw (ν i : Measure (Ω i)) (f i)) U
      (𝓝 (lpVectorLaw (ν₀ : Measure Ω₀) g)) := by
  apply euclideanWeak_of_tight_of_charFun
  · apply isTightMeasureSet_of_uniformSecondMoment _ B hB
    intro i
    obtain ⟨hi,he⟩ := lpVectorLaw_second (ν i : Measure (Ω i)) (f i)
    exact ⟨hi,he.trans_le (hBudget i)⟩
  · intro t
    simp_rw [lpVectorLaw_charFun]
    exact hP (fun j => t j)

#print axioms lpVectorLaw_tendsto
#print axioms lpVectorLaw_second
#print axioms lpVectorLaw_charFun
end Green17.SymmetricChaos
