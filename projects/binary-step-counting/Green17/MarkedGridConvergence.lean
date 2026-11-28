module
public import Green17.GridCellConvergence
public import Green17.CharacteristicTableEnergy

/-! Joint old/new characteristic table entries, with an optional target mark. -/
public section
open scoped Topology ENNReal BigOperators
namespace Green17.AtomFreeGrid
open Filter Set MeasureTheory
open CharacteristicQuantization CharacteristicRefinement FiniteFactorEnergy

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]

/-- The joint finite-grid cell itself is a continuity set. -/
theorem finiteGrid_table_null_frontier {K : Type*} [Fintype K] (μ : Measure Ω)
    (g : K → Ω → ℂ) (hg : ∀ k, Continuous (g k)) (M o₁ o₂ q : K → ℝ)
    (hq : ∀ k, 0 < q k)
    (hn : ∀ k, μ ((fun x => ‖g k x‖) ⁻¹' {M k}) = 0)
    (hr : ∀ k (j : ℤ), μ ((Complex.re ∘ g k) ⁻¹' {o₁ k+(j : ℝ)*q k}) = 0)
    (hi : ∀ k (j : ℤ), μ ((Complex.im ∘ g k) ⁻¹' {o₂ k+(j : ℝ)*q k}) = 0)
    (b : (k : K) → Option ↥(shiftedBins (M k) (o₁ k) (o₂ k) (q k))) :
    μ (frontier {x | ∀ k, shiftedFiniteLabel (M k) (o₁ k) (o₂ k) (q k) (hq k) (g k x) = b k}) = 0 := by
  have he : {x | ∀ k, shiftedFiniteLabel (M k) (o₁ k) (o₂ k) (q k) (hq k) (g k x) = b k} =
      ⋂ k, g k ⁻¹' clippedComplexCell (M k) (o₁ k) (o₂ k) (q k) ((b k).map Subtype.val) := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter,mem_preimage]
    apply forall_congr'
    intro k
    rw [clippedComplexCell_eq_fiber _ _ _ _ (hq k)]
    change _ ↔ shiftedLabel _ _ _ _ _ = _
    rw [← shiftedFiniteLabel_val _ _ _ _ (hq k)]
    exact (Option.map_injective Subtype.val_injective).eq_iff.symm
  rw [he]
  simpa only [Finset.mem_univ,iInter_true] using
    (null_frontier_finset_inter μ (Finset.univ : Finset K) _ (fun k _ =>
      clippedComplexCell_null_frontier (hg k) μ _ _ _ _ (hq k) (hn k) (hr k) (hi k) ((b k).map Subtype.val)))

/-- Joint old/new cells and the extra clopen indicator coordinate have convergent
real-valued table entries. This handles both mass and a 0/1 target moment. -/
theorem tendsto_mass_and_marked_mass {ι : Type*} [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    {l : Filter ι} {μ : ProbabilityMeasure Ω} {μs : ι → ProbabilityMeasure Ω}
    (hμ : Tendsto μs l (𝓝 μ)) (old E mark : Set Ω)
    (hold : (μ : Measure Ω) (frontier old) = 0) (hE : (μ : Measure Ω) (frontier E) = 0)
    (hmark : IsClopen mark) :
    Tendsto (fun i => ((μs i : Measure Ω) (old∩E)).toReal) l
      (𝓝 (((μ : Measure Ω) (old∩E)).toReal)) ∧
    Tendsto (fun i => ((μs i : Measure Ω) (old∩E∩mark)).toReal) l
      (𝓝 (((μ : Measure Ω) (old∩E∩mark)).toReal)) := by
  have H := null_frontier_inter (μ : Measure Ω) hold hE
  have Hmark : (μ : Measure Ω) (frontier mark) = 0 := by simp [hmark.frontier_eq]
  constructor
  · exact (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure Ω) _)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ H)
  · exact (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure Ω) _)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ
        (null_frontier_inter (μ : Measure Ω) H Hmark))

/-- For a 0/1 target, its empirical cell moment is exactly the weight of the
same cell decorated by a true indicator mark. -/
theorem cellMoment_eq_marked_cellMass {X Y : Type*} [Fintype X]
    (w : X → ℝ) (a : X → Y) (b : X → Bool) (y : Y) :
    cellMoment w (fun x => if b x then 1 else 0) a y =
      cellMass w (fun x => (a x,b x)) (y,true) := by
  classical
  unfold cellMoment cellMass
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : a x = y <;> cases hb : b x <;> simp [h,hb]

#print axioms finiteGrid_table_null_frontier
#print axioms tendsto_mass_and_marked_mass
#print axioms cellMoment_eq_marked_cellMass
end Green17.AtomFreeGrid
