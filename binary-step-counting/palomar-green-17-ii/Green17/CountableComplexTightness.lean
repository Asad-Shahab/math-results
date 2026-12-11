module
public import Green17.CountableGaussianTightness
public import Green17.CharacteristicWitnessTables

public section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators
namespace Green17.CharacteristicRefinement

/-- Compact base (in applications, phase and indicator flags) plus countably
many uniformly tight coordinates is uniformly tight. -/
theorem tight_compact_prod_countable {I K B E : Type*} [Encodable K]
    [TopologicalSpace B] [CompactSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
    [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
    (μ : I → Measure (B × (K → E)))
    (h : ∀ j : K, IsTightMeasureSet (Set.range fun i => (μ i).map fun x => x.2 j)) :
    IsTightMeasureSet (Set.range μ) := by
  classical
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  let w (j : ℕ) : ℝ≥0∞ := 2 ^ (-1 - (j : ℤ))
  have hw (j : ℕ) : 0 < ε * w j := by
    apply ENNReal.mul_pos hε.ne'
    change (2 : ℝ≥0∞) ^ (-1 - (j : ℤ)) ≠ 0
    rw [show -1 - (j : ℤ) = -((j + 1 : ℕ) : ℤ) by omega, ENNReal.zpow_neg, zpow_natCast]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.top_ne_ofNat.symm)
  choose C hC hc using fun j =>
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (h j) (ε * w (Encodable.encode j)) (hw _)
  refine ⟨(Set.univ : Set B) ×ˢ Set.pi Set.univ C,
    isCompact_univ.prod (by convert isCompact_pi_infinite hC using 1; ext x; simp [Set.mem_pi]), ?_⟩
  rintro _ ⟨i,rfl⟩
  have he : ((Set.univ : Set B) ×ˢ (Set.pi Set.univ C))ᶜ =
      ⋃ j : K, (fun x : B × (K → E) => x.2 j) ⁻¹' (C j)ᶜ := by
    ext x
    simp [Set.mem_pi]
  rw [he]
  refine (measure_iUnion_le _).trans ?_
  calc
    _ ≤ ∑' j, ε * w (Encodable.encode j) := by
      apply ENNReal.tsum_le_tsum
      intro j
      have hm : Measurable (fun x : B × (K → E) => x.2 j) := (measurable_pi_apply j).comp measurable_snd
      rw [← Measure.map_apply hm
        (hC j).isClosed.measurableSet.compl]
      exact hc j _ ⟨i,rfl⟩
    _ ≤ ∑' n, ε * w n := ENNReal.tsum_comp_le_tsum_of_injective Encodable.encode_injective (fun n => ε * w n)
    _ = ε := by rw [ENNReal.tsum_mul_left]; simp [w, ENNReal.tsum_two_zpow_neg_add_one]

theorem exists_tight_probability_ultralimit {I Ω : Type*}
    [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [T2Space Ω]
    (U : Ultrafilter I) (μ : I → ProbabilityMeasure Ω)
    (h : IsTightMeasureSet (Set.range fun i => (μ i : Measure Ω))) :
    ∃ ν : ProbabilityMeasure Ω, Tendsto μ (U : Filter I) (𝓝 ν) := by
  have he : {((m : ProbabilityMeasure Ω) : Measure Ω) | m ∈ Set.range μ} =
      Set.range (fun i => (μ i : Measure Ω)) := by
    ext m
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨μ i,⟨i,rfl⟩,rfl⟩
  have hc : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet (by rw [he]; exact h)
  obtain ⟨ν,_,hν⟩ := hc.ultrafilter_le_nhds (U.map μ)
    (.trans (by simp) (monotone_principal subset_closure))
  exact ⟨ν,hν⟩

theorem isTight_empirical_complex_of_energy {I : Type*} {X : I → Type*} [∀ i, Fintype (X i)]
    (w : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (v : ∀ i, X i → ℂ)
    (hv : ∀ i, CharacteristicQuantization.energy (w i) (v i) ≤ 1) :
    IsTightMeasureSet (Set.range (fun i => (empiricalProbability (w i) (hw i) (hw1 i) (v i) : Measure ℂ))) := by
  classical
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  by_cases htop : ε = ∞
  · exact ⟨∅,isCompact_empty,fun μ _ => htop ▸ le_top⟩
  have he : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) htop
  let R := Real.sqrt (1/ε.toReal)
  have hR : 0 < R := Real.sqrt_pos_of_pos (by positivity)
  have hR2 : R^2 = 1/ε.toReal := Real.sq_sqrt (by positivity)
  let C := Metric.closedBall (0 : ℂ) R
  have hC : IsCompact C := isCompact_closedBall _ _
  refine ⟨C,hC,?_⟩
  rintro μ ⟨i,rfl⟩
  rw [empiricalProbability_apply _ _ _ _ hC.isClosed.measurableSet.compl,← ENNReal.ofReal_toReal htop]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ x, (w i x * ‖v i x‖^2)/(R^2) := by
      apply Finset.sum_le_sum
      intro x _
      have hmem : v i x ∈ C ↔ ‖v i x‖ ≤ R := by simp [C,Metric.mem_closedBall,dist_zero_right]
      by_cases hx : R < ‖v i x‖
      · have hx' : v i x ∈ Cᶜ := by rw [Set.mem_compl_iff,hmem]; exact not_le.mpr hx
        rw [ite_eq_left hx',le_div_iff₀ (sq_pos_of_pos hR)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hx.le 2) (hw i x)
      · have hx' : v i x ∉ Cᶜ := by rw [Set.mem_compl_iff,not_not,hmem]; exact le_of_not_gt hx
        rw [ite_eq_right hx']
        exact div_nonneg (mul_nonneg (hw i x) (sq_nonneg _)) (sq_nonneg _)
    _ = CharacteristicQuantization.energy (w i) (v i)/(R^2) := by
      rw [CharacteristicQuantization.energy,Finset.sum_div]
    _ ≤ 1/(R^2) := div_le_div_of_nonneg_right (hv i) (sq_nonneg _)
    _ = ε.toReal := by rw [hR2,one_div,one_div,inv_inv]

#print axioms tight_compact_prod_countable
#print axioms isTight_empirical_complex_of_energy
end Green17.CharacteristicRefinement
