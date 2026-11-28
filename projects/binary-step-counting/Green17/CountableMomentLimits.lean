module
public import Green17.CountableJointTightness
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.Normed.Group.Basic

/-! Coordinatewise second-moment bounds imply existence of a weak joint
limit of the phases with countably many features on the original ultrafilter. -/
public section
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace Green17

theorem secondMoment_tight_tail {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    (U : Set (Measure X)) (f : X → E) (hf : Measurable f)
    (B : ℝ≥0∞) (hB : B ≠ ∞)
    (h : ∀ ν ∈ U, (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂ν) ≤ B)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ K : Set E, IsCompact K ∧ ∀ ν ∈ U, ν {x | f x ∉ K} ≤ ε := by
  by_cases htop : ε = ∞
  · exact ⟨∅,isCompact_empty,fun ν _ => htop ▸ le_top⟩
  let C := B+1
  have hC : C ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hB,by simp⟩
  have hC0 : C ≠ 0 := by simp [C]
  let d := C/ε
  have hd : d ≠ ∞ := ENNReal.div_ne_top hC hε.ne'
  have hd0 : d ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hC0,htop⟩
  let R := Real.sqrt d.toReal
  have hR : R^2 = d.toReal := Real.sq_sqrt ENNReal.toReal_nonneg
  refine ⟨Metric.closedBall 0 R,isCompact_closedBall _ _,fun ν hν => ?_⟩
  have hm : Measurable (fun x => ENNReal.ofReal (‖f x‖ ^ 2)) :=
    (hf.norm.pow_const 2).ennreal_ofReal
  have hs : {x | f x ∉ Metric.closedBall 0 R} ⊆ {x | d ≤ ENNReal.ofReal (‖f x‖ ^ 2)} := by
    intro x hx
    have hx' : R < ‖f x‖ := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
    change d ≤ ENNReal.ofReal (‖f x‖ ^ 2)
    rw [← ENNReal.ofReal_toReal hd,← hR]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Real.sqrt_nonneg _) hx'.le 2)
  calc
    _ ≤ ν {x | d ≤ ENNReal.ofReal (‖f x‖ ^ 2)} := measure_mono hs
    _ ≤ (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂ν)/d :=
      meas_ge_le_lintegral_div hm.aemeasurable hd0 hd
    _ ≤ B/d := by gcongr; exact h ν hν
    _ ≤ ε := by
      apply (ENNReal.div_le_iff_le_mul (Or.inl hd0) (Or.inl hd)).2
      rw [mul_comm,show d*ε = C from ENNReal.div_mul_cancel hε.ne' htop]
      exact le_self_add

theorem countable_joint_limit_of_second_moment
    {I C J : Type*} {E : J → Type*} [Countable J]
    [TopologicalSpace C] [T2Space C] [CompactSpace C] [MeasurableSpace C] [BorelSpace C]
    [SecondCountableTopology C]
    [∀ j, NormedAddCommGroup (E j)] [∀ j, ProperSpace (E j)]
    [∀ j, SecondCountableTopology (E j)] [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    (U : Ultrafilter I) (P : I → ProbabilityMeasure (C × ((j : J) → E j)))
    (B : J → ℝ≥0∞) (hB : ∀ j, B j ≠ ∞)
    (h : ∀ i j, (∫⁻ x, ENNReal.ofReal (‖x.2 j‖ ^ 2) ∂(P i).val) ≤ B j) :
    ∃ μ : ProbabilityMeasure (C × ((j : J) → E j)), Tendsto P (U : Filter I) (𝓝 μ) := by
  apply countable_joint_ultrafilter_limit U P
  intro j ε hε
  obtain ⟨K,hK,hTail⟩ := secondMoment_tight_tail (Set.range fun i => (P i).val)
    (fun x => x.2 j) ((measurable_pi_apply j).comp measurable_snd)
    (B j) (hB j) (by rintro _ ⟨i,rfl⟩; exact h i j) ε hε
  exact ⟨K,hK,fun i => hTail _ (Set.mem_range_self i)⟩

#print axioms countable_joint_limit_of_second_moment
end Green17
