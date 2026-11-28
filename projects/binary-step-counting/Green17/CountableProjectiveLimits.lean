module
public import Green17.CountableMomentLimits
public import Green17.PhaseCylinderIndependence

/-! Eventual moment bounds are enough to obtain a joint limit with every
finite projection correct on the original ultrafilter. -/
public section
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace Green17

theorem countable_projective_limit_of_eventual_second_moment
    {I C J : Type*} {E : J → Type*} [Countable J]
    [TopologicalSpace C] [T2Space C] [CompactSpace C] [MeasurableSpace C] [BorelSpace C]
    [SecondCountableTopology C]
    [∀ j, NormedAddCommGroup (E j)] [∀ j, ProperSpace (E j)]
    [∀ j, SecondCountableTopology (E j)] [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    (U : Ultrafilter I) (P : I → ProbabilityMeasure (C × ((j : J) → E j)))
    (B : J → ℝ≥0∞) (hB : ∀ j, B j ≠ ∞)
    (h : ∀ j, ∀ᶠ i in (U : Filter I), (∫⁻ x, ENNReal.ofReal (‖x.2 j‖ ^ 2) ∂(P i).val) ≤ B j) :
    ∃ μ : ProbabilityMeasure (C × ((j : J) → E j)),
      ∀ s : Finset J, Tendsto (fun i => (P i).map (Prod.map id s.restrict))
        (U : Filter I) (𝓝 (μ.map (Prod.map id s.restrict))) := by
  classical
  let X := C × ((j : J) → E j)
  let e (i : I) (j : J) : ℝ≥0∞ := ∫⁻ x : X, ENNReal.ofReal (‖x.2 j‖ ^ 2) ∂(P i).val
  let mask (i : I) (x : X) : X := (x.1,fun j => if e i j ≤ B j then x.2 j else 0)
  have hm (i : I) : Measurable (mask i) := by
    refine measurable_fst.prodMk (measurable_pi_iff.mpr fun j => ?_)
    change Measurable (fun x : X => if e i j ≤ B j then x.2 j else 0)
    split
    · exact (measurable_pi_apply j).comp measurable_snd
    · exact measurable_const
  let Q (i : I) := (P i).map (mask i)
  have hQ (i : I) (j : J) : (∫⁻ x : X, ENNReal.ofReal (‖x.2 j‖ ^ 2) ∂(Q i).val) ≤ B j := by
    change (∫⁻ x : X, ENNReal.ofReal (‖x.2 j‖ ^ 2) ∂((P i).val.map (mask i))) ≤ B j
    have hfun : Measurable (fun x : X => ENNReal.ofReal (‖x.2 j‖ ^ 2)) :=
      (((measurable_pi_apply j).comp measurable_snd).norm.pow_const 2).ennreal_ofReal
    rw [lintegral_map hfun (hm i)]
    change (∫⁻ x : X, ENNReal.ofReal (‖if e i j ≤ B j then x.2 j else 0‖ ^ 2) ∂(P i).val) ≤ B j
    by_cases hB' : e i j ≤ B j
    · simpa only [ite_eq_left hB'] using hB'
    · simp [hB']
      change (∫⁻ x, (0 : X → ℝ≥0∞) x ∂(P i).val) ≤ B j
      rw [lintegral_zero_fun]
      exact zero_le
  obtain ⟨μ,hμ⟩ := countable_joint_limit_of_second_moment U Q B hB hQ
  refine ⟨μ,fun s => ?_⟩
  let p : X → C × ((j : s) → E j) := Prod.map id s.restrict
  have hp : Continuous p := continuous_id.prodMap (continuous_pi fun j => continuous_apply j.val)
  have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ hp
  refine hl.congr' ?_
  have hs : ∀ᶠ i in (U : Filter I), ∀ j ∈ s, e i j ≤ B j :=
    (eventually_all_finset s).mpr (fun j _ => h j)
  filter_upwards [hs] with i hi
  apply Subtype.ext
  change (((P i).val.map (mask i)).map p) = (P i).val.map p
  rw [Measure.map_map hp.measurable (hm i)]
  congr 1
  funext x
  apply Prod.ext
  · rfl
  funext j
  change (if e i j ≤ B j then x.2 j else 0) = x.2 j
  exact ite_eq_left (hi j j.property)

#print axioms countable_projective_limit_of_eventual_second_moment
end Green17
