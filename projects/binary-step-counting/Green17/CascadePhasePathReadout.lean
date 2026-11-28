module
public import Green17.CascadeBoundedPhaseApproximation

public section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace Green17.PhaseHaar

/-- One measurable limit rule shared by all progression roles. Its value
outside the Borel convergence set is immaterial. -/
@[expose] noncomputable def complexPathLimit (x : ℕ → ℂ) : ℂ := by
  classical
  exact if h : CauchySeq x then (cauchySeq_tendsto_of_complete h).choose else 0

theorem complexPathLimit_eq_of_tendsto {x : ℕ → ℂ} {a : ℂ} (h : Tendsto x atTop (𝓝 a)) :
    complexPathLimit x = a := by
  have hc := h.cauchySeq
  unfold complexPathLimit
  rw [dif_pos hc]
  exact tendsto_nhds_unique (cauchySeq_tendsto_of_complete hc).choose_spec h

theorem measurableSet_complexPathCauchy : MeasurableSet {x : ℕ → ℂ | CauchySeq x} := by
  let R (k : ℕ) : ℝ := 1 / ((k : ℝ)+1)
  have hR (k : ℕ) : 0 < R k := by dsimp [R]; positivity
  have h0 : Tendsto R atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hEq : {x : ℕ → ℂ | CauchySeq x} =
      ⋂ k : ℕ, ⋃ m : ℕ, ⋂ n : ℕ, ⋂ (_ : m ≤ n), {x | dist (x n) (x m) < R k} := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter,mem_iUnion]
    rw [Metric.cauchySeq_iff']
    exact ⟨fun h k => h (R k) (hR k),fun h ε hε => by
      obtain ⟨k,hk⟩ := (h0.eventually (gt_mem_nhds hε)).exists
      obtain ⟨m,hm⟩ := h k
      exact ⟨m,fun n hn => (hm n hn).trans hk⟩⟩
  rw [hEq]
  exact .iInter fun k => .iUnion fun m => .iInter fun n => .iInter fun _ =>
    measurableSet_lt ((measurable_pi_apply n).dist (measurable_pi_apply m)) measurable_const

theorem measurable_complexPathLimit : Measurable complexPathLimit := by
  classical
  let B := {x : ℕ → ℂ | CauchySeq x}
  let f (n : ℕ) := B.piecewise (fun x : ℕ → ℂ => x n) (fun _ => 0)
  refine measurable_of_tendsto_metrizable (f := f) (fun n =>
    (measurable_pi_apply n).piecewise measurableSet_complexPathCauchy measurable_const) ?_
  rw [tendsto_pi_nhds]
  intro x
  by_cases hx : CauchySeq x
  · have hx' : x ∈ B := hx
    simpa only [f,Set.piecewise_eq_of_mem B _ _ hx',complexPathLimit,dif_pos hx] using
      (cauchySeq_tendsto_of_complete hx).choose_spec
  · have hx' : x ∉ B := hx
    simpa only [f,Set.piecewise_eq_of_notMem B _ _ hx',complexPathLimit,dif_neg hx] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))

/-- Summable mean truncated distance licenses a pointwise readout, without
needing higher moments of the weak limit. -/
theorem ae_complexPathLimit_of_summable_clipped {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : ℕ → Ω → ℂ) (g : Ω → ℂ)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (h : ∑' n, ENNReal.ofReal (∫ x, min 1 (dist (g x) (f n x)) ∂μ) ≠ ∞) :
    ∀ᵐ x ∂μ, complexPathLimit (fun n => f n x) = g x := by
  let d (n : ℕ) (x : Ω) : ℝ := min 1 (dist (g x) (f n x))
  have hd (n : ℕ) : Measurable (d n) := measurable_const.min (hg.dist (hf n))
  have h0 (n : ℕ) (x : Ω) : 0 ≤ d n x := le_min zero_le_one dist_nonneg
  have h1 (n : ℕ) (x : Ω) : d n x ≤ 1 := min_le_left _ _
  have hi (n : ℕ) : Integrable (d n) μ := Integrable.of_bound (hd n).aestronglyMeasurable 1 <|
    .of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (h0 n x)]; exact h1 n x
  have hEq (n : ℕ) : (∫⁻ x, ENNReal.ofReal (d n x) ∂μ) = ENNReal.ofReal (∫ x, d n x ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall (h0 n))).symm
  have hfin : (∫⁻ x, ∑' n, ENNReal.ofReal (d n x) ∂μ) ≠ ∞ := by
    rw [lintegral_tsum (fun n => (hd n).ennreal_ofReal.aemeasurable)]
    simpa only [hEq] using h
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum fun n => (hd n).ennreal_ofReal) hfin] with x hx
  apply complexPathLimit_eq_of_tendsto
  have H := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have hD : Tendsto (fun n => d n x) atTop (𝓝 0) := by
    have H' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp H
    simpa only [Function.comp_def,ENNReal.toReal_zero,ENNReal.toReal_ofReal (h0 _ x)] using H'
  rw [tendsto_iff_dist_tendsto_zero]
  apply (hD.congr' ?_)
  filter_upwards [hD.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have he : dist (g x) (f n x) < 1 := by
    by_contra! hh
    exact (not_lt_of_ge (by simpa [d,min_eq_left hh] : 1 ≤ d n x)) hn
  change min 1 (dist (g x) (f n x)) = dist (f n x) (g x)
  rw [min_eq_right he.le,dist_comm]

#print axioms ae_complexPathLimit_of_summable_clipped
end Green17.PhaseHaar
