module
public import Green17.PrimitiveWeakLimit
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Analysis.SpecificLimits.Basic

public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace Green17.SymmetricChaos

/-- Uniform tightness of each coordinate gives uniform tightness of a
countable product. The radii may grow with the coordinate. -/
theorem tight_countable_real_of_tight_coords {I : Type*} (μ : I → Measure (ℕ → ℝ))
    (h : ∀ j : ℕ, IsTightMeasureSet (Set.range fun i => (μ i).map fun x => x j)) :
    IsTightMeasureSet (Set.range μ) := by
  classical
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  let w (j : ℕ) : ℝ≥0∞ := 2 ^ (-1 - (j : ℤ))
  have hw (j : ℕ) : 0 < ε * w j := by
    apply ENNReal.mul_pos hε.ne'
    change (2 : ℝ≥0∞) ^ (-1 - (j : ℤ)) ≠ 0
    rw [show -1 - (j : ℤ) = -((j + 1 : ℕ) : ℤ) by omega, ENNReal.zpow_neg, zpow_natCast]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.top_ne_ofNat.symm)
  choose K hK hc using fun j =>
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (h j) (ε * w j) (hw j)
  refine ⟨Set.pi Set.univ K, (by convert isCompact_pi_infinite hK using 1; ext x; simp [Set.mem_pi]), ?_⟩
  rintro _ ⟨i,rfl⟩
  have he : (Set.pi Set.univ K)ᶜ = ⋃ j : ℕ, (fun x : ℕ → ℝ => x j) ⁻¹' (K j)ᶜ := by
    ext x
    simp [Set.mem_pi]
  rw [he]
  refine (measure_iUnion_le _).trans ?_
  calc
    _ ≤ ∑' j, ε * w j := by
      apply ENNReal.tsum_le_tsum
      intro j
      rw [← Measure.map_apply (measurable_pi_apply j) (hK j).isClosed.measurableSet.compl]
      exact hc j _ ⟨i,rfl⟩
    _ = ε := by rw [ENNReal.tsum_mul_left]; simp [w, ENNReal.tsum_two_zpow_neg_add_one]

/-- One common weak limit of a countable family of laws along the original
ultrafilter; no extraction of differing subsequences is needed. -/
theorem exists_countable_real_probability_limit {I : Type*} (U : Ultrafilter I)
    (μ : I → ProbabilityMeasure (ℕ → ℝ))
    (h : ∀ j : ℕ, IsTightMeasureSet
      (Set.range fun i => (μ i : Measure (ℕ → ℝ)).map fun x => x j)) :
    ∃ ν : ProbabilityMeasure (ℕ → ℝ), Tendsto μ (U : Filter I) (𝓝 ν) := by
  have ht := tight_countable_real_of_tight_coords (fun i => (μ i : Measure (ℕ → ℝ))) h
  have he : {((m : ProbabilityMeasure (ℕ → ℝ)) : Measure (ℕ → ℝ)) | m ∈ Set.range μ} =
      Set.range (fun i => (μ i : Measure (ℕ → ℝ))) := by
    ext m
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨μ i,⟨i,rfl⟩,rfl⟩
  have hc : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet (by rw [he]; exact ht)
  obtain ⟨ν,_,hν⟩ := hc.ultrafilter_le_nhds (U.map μ)
    (.trans (by simp) (monotone_principal subset_closure))
  exact ⟨ν,hν⟩

#print axioms exists_countable_real_probability_limit
end Green17.SymmetricChaos
