module
public import Green17.AtomFreeGrid
public import Green17.ShiftedCharacteristicQuantization
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Analysis.Complex.Norm

/-! Portmanteau convergence of joint clipped rectangular grid-cell entries. -/
public section
namespace Green17.AtomFreeGrid
open Filter Set MeasureTheory
open scoped Topology ENNReal BigOperators

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]

@[expose] def axisCell (o q : ℝ) (k : ℤ) : Set ℝ :=
  Ico (o+(k : ℝ)*q) (o+((k : ℝ)+1)*q)

/-- The extra cell `none` represents the entire discarded clipping tail. -/
@[expose] def clippedComplexCell (M o₁ o₂ q : ℝ) (j : Option (ℤ × ℤ)) : Set ℂ :=
  match j with
  | none => (fun z : ℂ => ‖z‖) ⁻¹' Ioi M
  | some (k,l) => ((fun z : ℂ => ‖z‖) ⁻¹' Iic M) ∩
      (Complex.re ⁻¹' axisCell o₁ q k ∩ Complex.im ⁻¹' axisCell o₂ q l)

theorem null_frontier_inter (μ : Measure Ω) {s t : Set Ω}
    (hs : μ (frontier s) = 0) (ht : μ (frontier t) = 0) :
    μ (frontier (s∩t)) = 0 :=
  measure_mono_null (frontier_inter_subset s t) (measure_union_null
    (measure_mono_null inter_subset_left hs) (measure_mono_null inter_subset_right ht))

theorem null_frontier_axis {g : Ω → ℝ} (hg : Continuous g) (μ : Measure Ω)
    (o q : ℝ) (hq : 0 < q) (k : ℤ)
    (h : ∀ k : ℤ, μ (g ⁻¹' {o+(k : ℝ)*q}) = 0) :
    μ (frontier (g ⁻¹' axisCell o q k)) = 0 := by
  apply measure_mono_null (hg.frontier_preimage_subset _)
  rw [axisCell,frontier_Ico (by linarith : o+(k : ℝ)*q < o+((k : ℝ)+1)*q)]
  change μ (g ⁻¹' ({o+(k : ℝ)*q} ∪ {o+((k : ℝ)+1)*q})) = 0
  rw [preimage_union]
  exact measure_union_null (h k) (by simpa only [Int.cast_add,Int.cast_one] using h (k+1))

theorem clippedComplexCell_null_frontier {g : Ω → ℂ} (hg : Continuous g) (μ : Measure Ω)
    (M o₁ o₂ q : ℝ) (hq : 0 < q)
    (hn : μ ((fun x => ‖g x‖) ⁻¹' {M}) = 0)
    (hr : ∀ k : ℤ, μ ((Complex.re ∘ g) ⁻¹' {o₁+(k : ℝ)*q}) = 0)
    (hi : ∀ k : ℤ, μ ((Complex.im ∘ g) ⁻¹' {o₂+(k : ℝ)*q}) = 0)
    (j : Option (ℤ × ℤ)) :
    μ (frontier (g ⁻¹' clippedComplexCell M o₁ o₂ q j)) = 0 := by
  have hnorm : μ (frontier ((fun x => ‖g x‖) ⁻¹' Iic M)) = 0 :=
    measure_mono_null ((hg.norm.frontier_preimage_subset _).trans
      (preimage_mono (frontier_Iic_subset _))) hn
  cases j with
  | none =>
    change μ (frontier ((fun x => ‖g x‖) ⁻¹' Ioi M)) = 0
    rw [← compl_Iic,preimage_compl,frontier_compl]
    exact hnorm
  | some kl =>
    rcases kl with ⟨k,l⟩
    exact null_frontier_inter μ hnorm (null_frontier_inter μ
      (null_frontier_axis (Complex.continuous_re.comp hg) μ o₁ q hq k hr)
      (null_frontier_axis (Complex.continuous_im.comp hg) μ o₂ q hq l hi))

/-- Finite intersections of continuity sets remain continuity sets. -/
theorem null_frontier_finset_inter {K : Type*} (μ : Measure Ω)
    (s : Finset K) (F : K → Set Ω)
    (h : ∀ k ∈ s, μ (frontier (F k)) = 0) :
    μ (frontier (⋂ k ∈ s, F k)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.set_biInter_insert]
    exact null_frontier_inter μ (h k (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Every entry of a finite table of grid labels has the exact weak-limit mass.
Additional discrete cells can be included separately using `null_frontier_finset_inter`. -/
theorem tendsto_clipped_table_entry {K ι : Type*} [Fintype K] [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    {l : Filter ι} {μ : ProbabilityMeasure Ω} {μs : ι → ProbabilityMeasure Ω}
    (hμ : Tendsto μs l (𝓝 μ))
    (g : K → Ω → ℂ) (hg : ∀ k, Continuous (g k)) (M o₁ o₂ q : K → ℝ)
    (hq : ∀ k, 0 < q k)
    (hn : ∀ k, (μ : Measure Ω) ((fun x => ‖g k x‖) ⁻¹' {M k}) = 0)
    (hr : ∀ k (j : ℤ), (μ : Measure Ω) ((Complex.re ∘ g k) ⁻¹' {o₁ k+(j : ℝ)*q k}) = 0)
    (hi : ∀ k (j : ℤ), (μ : Measure Ω) ((Complex.im ∘ g k) ⁻¹' {o₂ k+(j : ℝ)*q k}) = 0)
    (b : K → Option (ℤ × ℤ)) :
    let E : Set Ω := ⋂ k, g k ⁻¹' clippedComplexCell (M k) (o₁ k) (o₂ k) (q k) (b k)
    Tendsto (fun i => (μs i : Measure Ω) E) l (𝓝 ((μ : Measure Ω) E)) := by
  dsimp only
  apply ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ
  simpa only [Finset.mem_univ, iInter_true] using
    (null_frontier_finset_inter (μ : Measure Ω) (Finset.univ : Finset K) _ (fun k _ =>
    clippedComplexCell_null_frontier (hg k) _ _ _ _ _ (hq k) (hn k) (hr k) (hi k) (b k)))

theorem axisCell_mem_iff {o q x : ℝ} (hq : 0 < q) (k : ℤ) :
    x ∈ axisCell o q k ↔ ⌊(x-o)/q⌋ = k := by
  rw [Int.floor_eq_iff,le_div_iff₀ hq,div_lt_iff₀ hq]
  change (_ ≤ x ∧ x < _) ↔ _
  constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith

/-- These continuity cells are precisely the finite quantizer's fibers. -/
theorem clippedComplexCell_eq_fiber (M o₁ o₂ q : ℝ) (hq : 0 < q) (j : Option (ℤ × ℤ)) :
    clippedComplexCell M o₁ o₂ q j = {z |
      CharacteristicQuantization.shiftedLabel M o₁ o₂ q z = j} := by
  ext z
  cases j with
  | none =>
    by_cases hz : ‖z‖ ≤ M <;> simp [clippedComplexCell,CharacteristicQuantization.shiftedLabel,hz,
      not_lt_of_ge]
  | some kl =>
    rcases kl with ⟨k,l⟩
    by_cases hz : ‖z‖ ≤ M <;>
      simp [clippedComplexCell,CharacteristicQuantization.shiftedLabel,CharacteristicQuantization.shiftedBin,
        hz,axisCell_mem_iff hq,Prod.ext_iff]

/-- Choose a clipping threshold and independent rectangular shifts making every
cell of a continuous complex observable a continuity set of the given limit law. -/
theorem exists_clipped_grid_parameters [OpensMeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    {g : Ω → ℂ} (hg : Continuous g) (M₀ M₁ q : ℝ) (hM : M₀ < M₁) (hq : 0 < q) :
    ∃ M ∈ Ioo M₀ M₁, ∃ o₁ ∈ Ioo (0 : ℝ) q, ∃ o₂ ∈ Ioo (0 : ℝ) q,
      (μ : Measure Ω) ((fun x => ‖g x‖) ⁻¹' {M}) = 0 ∧
      (∀ j : ℤ, (μ : Measure Ω) ((Complex.re ∘ g) ⁻¹' {o₁+(j : ℝ)*q}) = 0) ∧
      (∀ j : ℤ, (μ : Measure Ω) ((Complex.im ∘ g) ⁻¹' {o₂+(j : ℝ)*q}) = 0) := by
  let m : Measure Ω := μ
  let ν₀ : Measure ℝ := m.map (fun x => ‖g x‖)
  let ν₁ : Measure ℝ := m.map (Complex.re ∘ g)
  let ν₂ : Measure ℝ := m.map (Complex.im ∘ g)
  have : IsFiniteMeasure ν₀ := by dsimp [ν₀]; infer_instance
  have : IsFiniteMeasure ν₁ := by dsimp [ν₁]; infer_instance
  have : IsFiniteMeasure ν₂ := by dsimp [ν₂]; infer_instance
  obtain ⟨M,hM',hn⟩ := exists_atom_free_threshold (fun _ : Unit => ν₀) M₀ M₁ hM
  obtain ⟨o₁,ho₁,hr⟩ := exists_atom_free_offset (fun _ : Unit => ν₁) q hq
  obtain ⟨o₂,ho₂,hi⟩ := exists_atom_free_offset (fun _ : Unit => ν₂) q hq
  refine ⟨M,hM',o₁,ho₁,o₂,ho₂,?_,?_,?_⟩
  · have H := hn ()
    rw [show ν₀ = m.map (fun x => ‖g x‖) from rfl,
      Measure.map_apply hg.norm.measurable (measurableSet_singleton _)] at H
    exact H
  · intro j
    have H := hr () j
    rw [show ν₁ = m.map (Complex.re ∘ g) from rfl,
      Measure.map_apply (Complex.continuous_re.comp hg).measurable (measurableSet_singleton _)] at H
    exact H
  · intro j
    have H := hi () j
    rw [show ν₂ = m.map (Complex.im ∘ g) from rfl,
      Measure.map_apply (Complex.continuous_im.comp hg).measurable (measurableSet_singleton _)] at H
    exact H

/-- Portmanteau for the actual finite subtype labels used in quantization. -/
theorem tendsto_finiteGrid_table_entry {K ι : Type*} [Fintype K] [OpensMeasurableSpace Ω]
    [HasOuterApproxClosed Ω] {l : Filter ι} {μ : ProbabilityMeasure Ω}
    {μs : ι → ProbabilityMeasure Ω} (hμ : Tendsto μs l (𝓝 μ))
    (g : K → Ω → ℂ) (hg : ∀ k, Continuous (g k)) (M o₁ o₂ q : K → ℝ)
    (hq : ∀ k, 0 < q k)
    (hn : ∀ k, (μ : Measure Ω) ((fun x => ‖g k x‖) ⁻¹' {M k}) = 0)
    (hr : ∀ k (j : ℤ), (μ : Measure Ω) ((Complex.re ∘ g k) ⁻¹' {o₁ k+(j : ℝ)*q k}) = 0)
    (hi : ∀ k (j : ℤ), (μ : Measure Ω) ((Complex.im ∘ g k) ⁻¹' {o₂ k+(j : ℝ)*q k}) = 0)
    (b : (k : K) → Option ↥(CharacteristicQuantization.shiftedBins (M k) (o₁ k) (o₂ k) (q k))) :
    let E : Set Ω := {x | ∀ k, CharacteristicQuantization.shiftedFiniteLabel
      (M k) (o₁ k) (o₂ k) (q k) (hq k) (g k x) = b k}
    Tendsto (fun i => (μs i : Measure Ω) E) l (𝓝 ((μ : Measure Ω) E)) := by
  dsimp only
  have he : {x | ∀ k, CharacteristicQuantization.shiftedFiniteLabel
      (M k) (o₁ k) (o₂ k) (q k) (hq k) (g k x) = b k} =
      ⋂ k, g k ⁻¹' clippedComplexCell (M k) (o₁ k) (o₂ k) (q k) ((b k).map Subtype.val) := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter,mem_preimage]
    apply forall_congr'
    intro k
    rw [clippedComplexCell_eq_fiber _ _ _ _ (hq k)]
    change _ ↔ CharacteristicQuantization.shiftedLabel _ _ _ _ _ = _
    rw [← CharacteristicQuantization.shiftedFiniteLabel_val _ _ _ _ (hq k)]
    exact (Option.map_injective Subtype.val_injective).eq_iff.symm
  rw [he]
  exact tendsto_clipped_table_entry hμ g hg M o₁ o₂ q hq hn hr hi (fun k => (b k).map Subtype.val)

#print axioms tendsto_finiteGrid_table_entry
#print axioms exists_clipped_grid_parameters
#print axioms clippedComplexCell_eq_fiber
#print axioms tendsto_clipped_table_entry
end Green17.AtomFreeGrid
