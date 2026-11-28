module
public import Green17.CharacteristicModelMartingale
public import Green17.CharacteristicTripleIdentification

/-! The ratio of marked cell mass to cell mass is the conditional expectation. -/
public section
open scoped Topology BigOperators
namespace Green17.CharacteristicModel
open Filter Set MeasureTheory
open Classical

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

@[expose] noncomputable def modelCellMean {Y : Type*} (μ : Measure Ω) (a : Ω → Y)
    (mark : Set Ω) (y : Y) : ℝ :=
  μ.real ((a ⁻¹' {y}) ∩ mark) / μ.real (a ⁻¹' {y})

theorem modelCellMean_mem {Y : Type*} (μ : Measure Ω) [IsFiniteMeasure μ]
    (a : Ω → Y) (mark : Set Ω) (y : Y) :
    0 ≤ modelCellMean μ a mark y ∧ modelCellMean μ a mark y ≤ 1 :=
  CharacteristicRefinement.cell_ratio_mem measureReal_nonneg (measureReal_mono inter_subset_left)

theorem modelCellMean_balance {Y : Type*} (μ : Measure Ω) [IsFiniteMeasure μ]
    (a : Ω → Y) (mark : Set Ω) (y : Y) :
    μ.real (a ⁻¹' {y}) * modelCellMean μ a mark y = μ.real ((a ⁻¹' {y}) ∩ mark) := by
  let p := μ.real (a ⁻¹' {y})
  let m := μ.real ((a ⁻¹' {y}) ∩ mark)
  change p*(m/p) = m
  by_cases hp : p = 0
  · have hm : m = 0 := le_antisymm (hp ▸ measureReal_mono inter_subset_left) measureReal_nonneg
    simp [hm]
  · field_simp

private theorem integral_cell_sum {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (μ : Measure Ω) [IsFiniteMeasure μ]
    (a : Ω → Y) (ha : Measurable a) (v : Y → ℝ) (s : Set Ω) :
    (∫ x in s, v (a x) ∂μ) = ∑ y, (μ.restrict s).real (a ⁻¹' {y}) * v y := by
  have he (x : Ω) : v (a x) = ∑ y : Y, (a ⁻¹' {y}).indicator (fun _ => v y) x := by
    symm
    rw [Finset.sum_eq_single (a x)]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  simp_rw [he]
  rw [integral_finsetSum _ (fun y _ => (integrable_const (v y)).indicator
    ((measurableSet_singleton y).preimage ha))]
  apply Finset.sum_congr rfl
  intro y _
  rw [integral_indicator_const _ ((measurableSet_singleton y).preimage ha),smul_eq_mul]

private theorem integral_mark_cell_sum {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (μ : Measure Ω) [IsFiniteMeasure μ]
    (a : Ω → Y) (ha : Measurable a) (mark s : Set Ω) (hmark : MeasurableSet mark) :
    (∫ x in s, mark.indicator (fun _ => (1 : ℝ)) x ∂μ) =
      ∑ y, (μ.restrict s).real ((a ⁻¹' {y}) ∩ mark) := by
  have he (x : Ω) : mark.indicator (fun _ => (1 : ℝ)) x =
      ∑ y : Y, ((a ⁻¹' {y}) ∩ mark).indicator (fun _ => (1 : ℝ)) x := by
    symm
    rw [Finset.sum_eq_single (a x)]
    · by_cases hx : x ∈ mark <;> simp [hx]
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  simp_rw [he]
  rw [integral_finsetSum _ (fun y _ => (integrable_const (1 : ℝ)).indicator
    (((measurableSet_singleton y).preimage ha).inter hmark))]
  apply Finset.sum_congr rfl
  intro y _
  rw [integral_indicator_const _ (((measurableSet_singleton y).preimage ha).inter hmark),smul_eq_mul,mul_one]

/-- The finite marked-table ratio evaluated at a finite label is a version
of the conditional expectation of the true-mark indicator. -/
theorem modelCellMean_ae_eq_condExp {Y : Type*} [Fintype Y] [mY : MeasurableSpace Y]
    [MeasurableSingletonClass Y] (μ : Measure Ω) [IsFiniteMeasure μ]
    (a : Ω → Y) (ha : Measurable a) (mark : Set Ω) (hmark : MeasurableSet mark) :
    (fun x => modelCellMean μ a mark (a x)) =ᵐ[μ]
      μ[mark.indicator (fun _ => (1 : ℝ)) | mY.comap a] := by
  have hm : mY.comap a ≤ mΩ := ha.comap_le
  have hv : Measurable (modelCellMean μ a mark) := measurable_of_countable _
  have hvSmall : @Measurable Ω ℝ (mY.comap a) _ (fun x => modelCellMean μ a mark (a x)) :=
    hv.comp (fun _ hs => MeasurableSpace.measurableSet_comap.mpr ⟨_,hs,rfl⟩)
  refine ae_eq_condExp_of_forall_setIntegral_eq hm ((integrable_const (1 : ℝ)).indicator hmark)
    (fun _ _ _ => ?_) (fun s hs _ => ?_) hvSmall.stronglyMeasurable.aestronglyMeasurable
  · exact (Integrable.of_bound (hv.comp ha).aestronglyMeasurable 1 <| .of_forall fun x => by
      rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (modelCellMean_mem μ a mark (a x)).1]
      exact (modelCellMean_mem μ a mark (a x)).2).integrableOn
  · rw [integral_cell_sum μ a ha, integral_mark_cell_sum μ a ha mark s hmark]
    obtain ⟨B,_,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    apply Finset.sum_congr rfl
    intro y _
    have hCell := (measurableSet_singleton y).preimage ha
    rw [measureReal_restrict_apply hCell, measureReal_restrict_apply (hCell.inter hmark)]
    by_cases hy : y ∈ B
    · have he : (a ⁻¹' {y}) ∩ a ⁻¹' B = a ⁻¹' {y} := by
        ext x
        simp only [mem_inter_iff,mem_preimage,mem_singleton_iff]
        exact and_iff_left_of_imp (fun h => h.symm ▸ hy)
      have ht : ((a ⁻¹' {y}) ∩ mark) ∩ a ⁻¹' B = (a ⁻¹' {y}) ∩ mark := by
        rw [inter_right_comm,he]
      rw [he,ht,modelCellMean_balance]
    · have he : (a ⁻¹' {y}) ∩ a ⁻¹' B = ∅ := by
        ext x
        simp only [mem_inter_iff,mem_preimage,mem_singleton_iff,mem_empty_iff_false,iff_false]
        exact fun h => hy (h.1 ▸ h.2)
      have ht : ((a ⁻¹' {y}) ∩ mark) ∩ a ⁻¹' B = ∅ := by
        rw [inter_right_comm,he,empty_inter]
      simp [he,ht]

/-- The actual common-law integral is the exact finite table polynomial for
its cell masses and marked marginal means. -/
theorem modelCellMean_three_role_table {Θ Y : Type*} [MeasurableSpace Θ] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure Ω) (ν : Measure Θ) [IsFiniteMeasure ν]
    (a : Ω → Y) (ha : Measurable a) (mark : Set Ω)
    (r₀ r₁ r₂ : Θ → Ω) (hr₀ : Measurable r₀) (hr₁ : Measurable r₁) (hr₂ : Measurable r₂) :
    let Q (x : Θ) : Fin 3 → Y :=
      CharacteristicRefinement.roleWord (a (r₀ x)) (a (r₁ x)) (a (r₂ x))
    (∫ x, modelCellMean μ a mark (a (r₀ x)) * modelCellMean μ a mark (a (r₁ x)) *
      modelCellMean μ a mark (a (r₂ x)) ∂ν) =
      ∑ b : Fin 3 → Y, ν.real (Q ⁻¹' {b}) * ∏ j : Fin 3, modelCellMean μ a mark (b j) := by
  dsimp only
  let Q (x : Θ) : Fin 3 → Y :=
    CharacteristicRefinement.roleWord (a (r₀ x)) (a (r₁ x)) (a (r₂ x))
  have hQ : Measurable Q := by
    apply Measurable.of_eval
    intro j
    fin_cases j
    · exact ha.comp hr₀
    · exact ha.comp hr₁
    · exact ha.comp hr₂
  have H := integral_cell_sum ν Q hQ
    (fun b => ∏ j : Fin 3, modelCellMean μ a mark (b j)) Set.univ
  simpa [Q,CharacteristicRefinement.roleWord,Fin.prod_univ_three] using H

#print axioms modelCellMean_three_role_table
#print axioms modelCellMean_ae_eq_condExp
end Green17.CharacteristicModel
