module
public import Green17.CharacteristicUltralimit
public import Green17.MarkedGridConvergence
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! A tight marked witness law and compatible tables on the original ultrafilter. -/
public section
open scoped BigOperators ENNReal Topology
namespace Green17.CharacteristicRefinement
open Filter Set MeasureTheory FiniteFactorEnergy CharacteristicQuantization AtomFreeGrid
open Classical

@[expose] noncomputable def empiricalProbability {X Z : Type*} [Fintype X] [MeasurableSpace Z]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) (F : X → Z) :
    ProbabilityMeasure Z :=
  ⟨∑ x, ENNReal.ofReal (w x) • Measure.dirac (F x), by
    constructor
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply,Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hw x), h1, ENNReal.ofReal_one]⟩

theorem empiricalProbability_apply {X Z : Type*} [Fintype X] [MeasurableSpace Z]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) (F : X → Z)
    {s : Set Z} (hs : MeasurableSet s) :
    (empiricalProbability w hw h1 F : Measure Z) s =
      ENNReal.ofReal (∑ x, if F x ∈ s then w x else 0) := by
  change (∑ x, ENNReal.ofReal (w x) • Measure.dirac (F x)) s = _
  rw [Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro x _
    by_cases h : F x ∈ s <;>
      simp [Measure.smul_apply,Measure.dirac_apply',hs,Set.indicator,h]
  · intro x _
    split <;> simp [hw]

theorem empiricalProbability_toReal {X Z : Type*} [Fintype X] [MeasurableSpace Z]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) (F : X → Z)
    {s : Set Z} (hs : MeasurableSet s) :
    ((empiricalProbability w hw h1 F : Measure Z) s).toReal =
      ∑ x, if F x ∈ s then w x else 0 := by
  rw [empiricalProbability_apply _ _ _ _ hs, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun x _ => by split <;> simp [hw]

/-- Weak neighbourhood limit of old discrete cells, a target bit, and a
uniformly L²-bounded complex witness, without passing to a subsequence. -/
theorem exists_marked_witness_law {ι Y : Type*} [Finite Y]
    [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (U : Ultrafilter ι) {X : ι → Type*} [∀ i, Fintype (X i)]
    (w : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (a : ∀ i, X i → Y) (mark : ∀ i, X i → Bool) (V : ∀ i, X i → ℂ)
    (hV : ∀ i, CharacteristicQuantization.energy (w i) (V i) ≤ 1) :
    ∃ μ : ProbabilityMeasure (Y × Bool × ℂ),
      Tendsto (fun i => empiricalProbability (w i) (hw i) (hw1 i)
        (fun x => (a i x,mark i x,V i x))) (U : Filter ι) (𝓝 μ) := by
  let Z := Y × Bool × ℂ
  let F (i : ι) (x : X i) : Z := (a i x,mark i x,V i x)
  let P (i : ι) := empiricalProbability (w i) (hw i) (hw1 i) (F i)
  have H : IsTightMeasureSet {x : Measure Z | ∃ μ ∈ Set.range P, (μ : Measure Z) = x} := by
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε hε
    by_cases htop : ε = ∞
    · exact ⟨∅,isCompact_empty,fun μ _ => htop ▸ le_top⟩
    have he : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) htop
    let R := Real.sqrt (1/ε.toReal)
    have hR : 0 < R := Real.sqrt_pos_of_pos (by positivity)
    have hR2 : R^2 = 1/ε.toReal := Real.sq_sqrt (by positivity)
    let K : Set Z := (Set.univ : Set Y) ×ˢ ((Set.univ : Set Bool) ×ˢ Metric.closedBall (0 : ℂ) R)
    have hK : IsCompact K := isCompact_univ.prod (isCompact_univ.prod (isCompact_closedBall _ _))
    refine ⟨K,hK,?_⟩
    rintro μ ⟨μ',⟨i,rfl⟩,rfl⟩
    rw [empiricalProbability_apply _ _ _ _ hK.isClosed.measurableSet.compl,← ENNReal.ofReal_toReal htop]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∑ x, (w i x * ‖V i x‖^2)/(R^2) := by
        apply Finset.sum_le_sum
        intro x _
        have hmem : F i x ∈ K ↔ ‖V i x‖ ≤ R := by
          change (a i x,(mark i x,V i x)) ∈
            (Set.univ : Set Y) ×ˢ ((Set.univ : Set Bool) ×ˢ Metric.closedBall (0 : ℂ) R) ↔ _
          rw [Set.mem_prod,Set.mem_prod]
          simp only [Set.mem_univ,true_and,Metric.mem_closedBall,dist_zero_right]
        by_cases hx : R < ‖V i x‖
        · have hx' : F i x ∈ Kᶜ := by rw [Set.mem_compl_iff,hmem]; exact not_le.mpr hx
          rw [ite_eq_left hx',le_div_iff₀ (sq_pos_of_pos hR)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hx.le 2) (hw i x)
        · have hx' : F i x ∉ Kᶜ := by rw [Set.mem_compl_iff,not_not,hmem]; exact le_of_not_gt hx
          rw [ite_eq_right hx']
          exact div_nonneg (mul_nonneg (hw i x) (sq_nonneg _)) (sq_nonneg _)
      _ = CharacteristicQuantization.energy (w i) (V i)/(R^2) := by
        rw [CharacteristicQuantization.energy, Finset.sum_div]
      _ ≤ 1/(R^2) := div_le_div_of_nonneg_right (hV i) (sq_nonneg _)
      _ = ε.toReal := by rw [hR2,one_div,one_div,inv_inv]
  have hcompact : IsCompact (closure (Set.range P)) := isCompact_closure_of_isTightMeasureSet H
  obtain ⟨μ,_,hμ⟩ := hcompact.ultrafilter_le_nhds' (U.map P) (Ultrafilter.mem_map.mpr
    (Filter.Eventually.of_forall (fun i => subset_closure (Set.mem_range_self i))))
  rw [Ultrafilter.coe_map] at hμ
  exact ⟨μ,hμ⟩

/-- The tightness need only hold on the ultrafilter. Modify the sequence on its
complement without changing the weak limit. -/
theorem exists_eventual_marked_witness_law {ι Y : Type*} [Finite Y]
    [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (U : Ultrafilter ι) {X : ι → Type*} [∀ i, Fintype (X i)]
    (w : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (a : ∀ i, X i → Y) (mark : ∀ i, X i → Bool) (V : ∀ i, X i → ℂ)
    (hV : ∀ᶠ i in (U : Filter ι), CharacteristicQuantization.energy (w i) (V i) ≤ 1) :
    ∃ μ : ProbabilityMeasure (Y × Bool × ℂ),
      Tendsto (fun i => empiricalProbability (w i) (hw i) (hw1 i)
        (fun x => (a i x,mark i x,V i x))) (U : Filter ι) (𝓝 μ) := by
  let W (i : ι) (x : X i) := if CharacteristicQuantization.energy (w i) (V i) ≤ 1 then V i x else 0
  have hW (i : ι) : CharacteristicQuantization.energy (w i) (W i) ≤ 1 := by
    by_cases h : CharacteristicQuantization.energy (w i) (V i) ≤ 1
    · simp [W,h]
    · have hWzero : W i = fun _ => 0 := by funext x; simp [W,h]
      rw [hWzero]
      simp [CharacteristicQuantization.energy]
  obtain ⟨μ,hμ⟩ := exists_marked_witness_law U w hw hw1 a mark W hW
  refine ⟨μ,hμ.congr' ?_⟩
  filter_upwards [hV] with i hi
  simp [W,hi]

#print axioms exists_eventual_marked_witness_law
#print axioms exists_marked_witness_law
end Green17.CharacteristicRefinement
