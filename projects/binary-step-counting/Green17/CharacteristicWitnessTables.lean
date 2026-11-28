module
public import Green17.CharacteristicWitnessLaw

/-! Old and refined characteristic tables extracted compatibly from one marked weak law. -/
public section
open scoped BigOperators ENNReal Topology
namespace Green17.CharacteristicRefinement
open Filter Set MeasureTheory FiniteFactorEnergy CharacteristicQuantization AtomFreeGrid
open Classical

theorem clippedComplexCell_measurable (M o₁ o₂ q : ℝ) (j : Option (ℤ × ℤ)) :
    MeasurableSet (clippedComplexCell M o₁ o₂ q j) := by
  cases j with
  | none => exact measurableSet_Ioi.preimage continuous_norm.measurable
  | some kl =>
    rcases kl with ⟨k,l⟩
    exact (measurableSet_Iic.preimage continuous_norm.measurable).inter
      ((measurableSet_Ico.preimage Complex.continuous_re.measurable).inter
        (measurableSet_Ico.preimage Complex.continuous_im.measurable))

theorem shiftedFiniteLabel_fiber {M o₁ o₂ q : ℝ} (hq : 0 < q)
    (j : Option ↥(shiftedBins M o₁ o₂ q)) :
    {z | shiftedFiniteLabel M o₁ o₂ q hq z = j} =
      clippedComplexCell M o₁ o₂ q (j.map Subtype.val) := by
  ext z
  rw [clippedComplexCell_eq_fiber _ _ _ _ hq]
  change shiftedFiniteLabel M o₁ o₂ q hq z = j ↔ shiftedLabel M o₁ o₂ q z = _
  rw [← shiftedFiniteLabel_val _ _ _ _ hq]
  exact (Option.map_injective Subtype.val_injective).eq_iff.symm

/-- Any finite continuity partition of a marked empirical weak law defines a
compatible cell-mass and target-moment table. -/
@[expose] noncomputable def tableLimit_of_marked_empirical {ι Z B : Type*}
    [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] [HasOuterApproxClosed Z]
    {l : Filter ι} {X : ι → Type*} [∀ i, Fintype (X i)]
    (w : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (F : ∀ i, X i → Z) (A : Z → B) (mark : Z → Bool) (hmark : Continuous mark)
    (μ : ProbabilityMeasure Z)
    (hμ : Tendsto (fun i => empiricalProbability (w i) (hw i) (hw1 i) (F i)) l (𝓝 μ))
    (hB : ∀ b, MeasurableSet {z | A z = b})
    (hb : ∀ b, (μ : Measure Z) (frontier {z | A z = b}) = 0) :
    TableLimit l w (fun i x => if mark (F i x) then 1 else 0) (fun i x => A (F i x)) where
  masses b := ((μ : Measure Z) {z | A z = b}).toReal
  moments b := ((μ : Measure Z) ({z | A z = b} ∩ {z | mark z = true})).toReal
  mass_tendsto b := by
    have H := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ (hb b)
    have HT := (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure Z) _)).comp H
    have he (i : ι) : ((empiricalProbability (w i) (hw i) (hw1 i) (F i) : Measure Z)
        {z | A z = b}).toReal = cellMass (w i) (fun x => A (F i x)) b :=
      empiricalProbability_toReal _ _ _ _ (hB b)
    exact HT.congr' (.of_forall he)
  moment_tendsto b := by
    have hmc : IsClopen {z | mark z = true} := by
      exact (isClopen_discrete ({true} : Set Bool)).preimage hmark
    have Hmark : (μ : Measure Z) (frontier {z | mark z = true}) = 0 := by
      rw [hmc.frontier_eq,measure_empty]
    have H := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ
      (null_frontier_inter (μ : Measure Z) (hb b) Hmark)
    have HT := (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure Z) _)).comp H
    have he (i : ι) : ((empiricalProbability (w i) (hw i) (hw1 i) (F i) : Measure Z)
        ({z | A z = b} ∩ {z | mark z = true})).toReal =
        cellMoment (w i) (fun x => if mark (F i x) then 1 else 0) (fun x => A (F i x)) b := by
      rw [empiricalProbability_toReal _ _ _ _ ((hB b).inter hmc.isClosed.measurableSet),
        cellMoment_eq_marked_cellMass]
      unfold cellMass
      apply Finset.sum_congr rfl
      intro x _
      by_cases h₁ : A (F i x) = b <;> cases h₂ : mark (F i x) <;> simp [h₁,h₂]
    exact HT.congr' (.of_forall he)

theorem empiricalProbability_map {X Z T : Type*} [Fintype X] [MeasurableSpace Z]
    [MeasurableSpace T] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (V : X → Z) (g : Z → T) (hg : Measurable g) :
    (empiricalProbability w hw hw1 V).map g = empiricalProbability w hw hw1 (g ∘ V) := by
  apply Subtype.ext
  apply Measure.ext
  intro s hs
  change (Measure.map g (empiricalProbability w hw hw1 V : Measure Z)) s =
    (empiricalProbability w hw hw1 (g ∘ V) : Measure T) s
  rw [Measure.map_apply hg hs]
  exact (empiricalProbability_apply w hw hw1 V (hg hs)).trans
    (empiricalProbability_apply w hw hw1 (g ∘ V) hs).symm

/-- The actual clipped grid is atom-free under the complex witness marginal. -/
structure WitnessGridBoundary (μ : Measure ℂ) (M o₁ o₂ q : ℝ) : Prop where
  norm_null : μ ((fun z : ℂ => ‖z‖) ⁻¹' {M}) = 0
  re_null : ∀ j : ℤ, μ (Complex.re ⁻¹' {o₁+(j : ℝ)*q}) = 0
  im_null : ∀ j : ℤ, μ (Complex.im ⁻¹' {o₂+(j : ℝ)*q}) = 0

/-- Store the particular atom-free grid together with the actual complex
empirical limit. This survives extending the characteristic factor. -/
@[expose] def WitnessGridLimit {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, Fintype (X i)]
    (w : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (V : ∀ i, X i → ℂ) (M o₁ o₂ q : ℝ) : Prop :=
  ∃ ζ : ProbabilityMeasure ℂ,
    Tendsto (fun i => empiricalProbability (w i) (hw i) (hw1 i) (V i)) l (𝓝 ζ) ∧
    WitnessGridBoundary (ζ : Measure ℂ) M o₁ o₂ q

/-- From one weak marked law, choose a common atom-free grid and obtain both
the original label table and the refined-pair table. -/
theorem exists_compatible_shifted_tables {ι Y : Type*} [Finite Y]
    [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {l : Filter ι} {X : ι → Type*} [∀ i, Fintype (X i)]
    (w : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (a : ∀ i, X i → Y) (mark : ∀ i, X i → Bool) (V : ∀ i, X i → ℂ)
    (μ : ProbabilityMeasure (Y × Bool × ℂ))
    (hμ : Tendsto (fun i => empiricalProbability (w i) (hw i) (hw1 i)
      (fun x => (a i x,mark i x,V i x))) l (𝓝 μ))
    (M₀ M₁ q : ℝ) (hM : M₀ < M₁) (hq : 0 < q) :
    ∃ M ∈ Ioo M₀ M₁, ∃ o₁ ∈ Ioo (0 : ℝ) q, ∃ o₂ ∈ Ioo (0 : ℝ) q,
      WitnessGridLimit (l := l) w hw hw1 V M o₁ o₂ q ∧
      Nonempty (TableLimit l w (fun i x => if mark i x then 1 else 0) a) ∧
      Nonempty (TableLimit l w (fun i x => if mark i x then 1 else 0)
        (fun i x => (a i x,shiftedFiniteLabel M o₁ o₂ q hq (V i x)))) := by
  let Z := Y × Bool × ℂ
  let F (i : ι) (x : X i) : Z := (a i x,mark i x,V i x)
  let Aold (z : Z) : Y := z.1
  let Bmark (z : Z) : Bool := z.2.1
  let G (z : Z) : ℂ := z.2.2
  have hg : Continuous G := continuous_snd.comp continuous_snd
  have hm : Continuous Bmark := continuous_fst.comp continuous_snd
  have ha : Continuous Aold := continuous_fst
  obtain ⟨M,hM',o₁,ho₁,o₂,ho₂,hn,hr,hi⟩ :=
    exists_clipped_grid_parameters μ hg M₀ M₁ q hM hq
  have hOld (y : Y) : IsClopen {z | Aold z = y} :=
    (isClopen_discrete ({y} : Set Y)).preimage ha
  have hNull (y : Y) : (μ : Measure Z) (frontier {z | Aold z = y}) = 0 := by
    rw [(hOld y).frontier_eq,measure_empty]
  let Anew (z : Z) := (Aold z,shiftedFiniteLabel M o₁ o₂ q hq (G z))
  have hEq (y : Y × Option ↥(shiftedBins M o₁ o₂ q)) :
      {z | Anew z = y} = {z | Aold z = y.1} ∩ G ⁻¹' clippedComplexCell M o₁ o₂ q (y.2.map Subtype.val) := by
    rw [← shiftedFiniteLabel_fiber hq]
    ext z
    simp only [Anew,mem_ofPred_eq,mem_inter_iff,mem_preimage]
    exact Prod.ext_iff
  refine ⟨M,hM',o₁,ho₁,o₂,ho₂,?_,?_,?_⟩
  · refine ⟨μ.map (f := G),?_,?_⟩
    · have H := (ProbabilityMeasure.continuous_map hg).tendsto μ |>.comp hμ
      refine H.congr' (.of_forall fun i => ?_)
      exact empiricalProbability_map _ _ _ (F i) G hg.measurable
    · constructor
      · rw [ProbabilityMeasure.toMeasure_map μ,Measure.map_apply hg.measurable
          (continuous_norm.measurable (measurableSet_singleton _))]
        exact hn
      · intro j
        rw [ProbabilityMeasure.toMeasure_map μ,Measure.map_apply hg.measurable
          (Complex.continuous_re.measurable (measurableSet_singleton _))]
        exact hr j
      · intro j
        rw [ProbabilityMeasure.toMeasure_map μ,Measure.map_apply hg.measurable
          (Complex.continuous_im.measurable (measurableSet_singleton _))]
        exact hi j
  · exact ⟨tableLimit_of_marked_empirical w hw hw1 F Aold Bmark hm μ hμ
      (fun y => (hOld y).isClosed.measurableSet) hNull⟩
  · refine ⟨tableLimit_of_marked_empirical w hw hw1 F Anew Bmark hm μ hμ ?_ ?_⟩
    · intro y
      rw [hEq]
      exact (hOld y.1).isClosed.measurableSet.inter
        ((clippedComplexCell_measurable _ _ _ _ _).preimage hg.measurable)
    · intro y
      rw [hEq]
      exact null_frontier_inter (μ : Measure Z) (hNull y.1)
        (clippedComplexCell_null_frontier hg (μ : Measure Z) _ _ _ _ hq hn hr hi (y.2.map Subtype.val))

#print axioms tableLimit_of_marked_empirical
#print axioms exists_compatible_shifted_tables
end Green17.CharacteristicRefinement
