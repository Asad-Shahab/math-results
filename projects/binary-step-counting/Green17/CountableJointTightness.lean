module
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Uniform marginal tightness yields weak ultrafilter limits for a compact
coordinate together with countably many other coordinates. -/
public section
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace Green17

theorem countable_joint_ultrafilter_limit
    {I C J : Type*} {E : J → Type*} [Countable J]
    [TopologicalSpace C] [T2Space C] [CompactSpace C] [MeasurableSpace C] [BorelSpace C]
    [SecondCountableTopology C]
    [∀ j, TopologicalSpace (E j)] [∀ j, T2Space (E j)]
    [∀ j, SecondCountableTopology (E j)] [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    (U : Ultrafilter I) (P : I → ProbabilityMeasure (C × ((j : J) → E j)))
    (h : ∀ (j : J) (δ : ℝ≥0∞), 0 < δ → ∃ K : Set (E j), IsCompact K ∧
      ∀ i : I, (P i).val {x | x.2 j ∉ K} ≤ δ) :
    ∃ μ : ProbabilityMeasure (C × ((j : J) → E j)),
      Tendsto P (U : Filter I) (𝓝 μ) := by
  classical
  let : Encodable J := Encodable.ofCountable J
  have H : IsTightMeasureSet {x : Measure (C × ((j : J) → E j)) |
      ∃ μ ∈ Set.range P, (μ : Measure (C × ((j : J) → E j))) = x} := by
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε hε
    by_cases htop : ε = ∞
    · exact ⟨∅,isCompact_empty,fun ν _ => htop ▸ le_top⟩
    let a : J → ℝ≥0∞ := fun j => (ε / 2) * (2⁻¹ : ℝ≥0∞)^Encodable.encode j
    have ha (j : J) : 0 < a j := by
      unfold a
      exact ENNReal.mul_pos (by simp [hε.ne']) (pow_ne_zero _ (by simp))
    choose K hK hprob using fun j : J => h j (a j) (ha j)
    let box : Set (C × ((j : J) → E j)) := (univ : Set C) ×ˢ Set.pi univ K
    refine ⟨box,isCompact_univ.prod (isCompact_univ_pi hK),?_⟩
    rintro ν ⟨ν',⟨i,rfl⟩,rfl⟩
    have hbox : boxᶜ = ⋃ j, {x : C × ((j : J) → E j) | x.2 j ∉ K j} := by
      ext x
      simp [box,Set.mem_pi,not_forall]
    rw [hbox]
    calc
      _ ≤ ∑' j, (P i).val {x | x.2 j ∉ K j} := measure_iUnion_le _
      _ ≤ ∑' j, a j := ENNReal.tsum_le_tsum fun j => hprob j i
      _ ≤ ε := by
        rw [show (∑' j, a j) = (ε/2) * ∑' j : J, (2⁻¹ : ℝ≥0∞)^Encodable.encode j
          from ENNReal.tsum_mul_left]
        calc
          _ ≤ (ε/2)*2 := by
            gcongr
            exact ENNReal.tsum_geometric_two_encode_le_two
          _ = ε := ENNReal.div_mul_cancel (by simp) (by simp)
  have hcompact : IsCompact (closure (Set.range P)) := isCompact_closure_of_isTightMeasureSet H
  obtain ⟨μ,_,hμ⟩ := hcompact.ultrafilter_le_nhds' (U.map P) (Ultrafilter.mem_map.mpr
    (Filter.Eventually.of_forall (fun i => subset_closure (Set.mem_range_self i))))
  rw [Ultrafilter.coe_map] at hμ
  exact ⟨μ,hμ⟩

#print axioms countable_joint_ultrafilter_limit
end Green17
