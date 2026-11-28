module
public import Green17.CharacteristicWitnessTables
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Separation.Regular

public section
open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators
namespace Green17.GaussianCounting

@[expose] def tripleEvent {X : Type*} (A : Set X) : Set (Fin 3 → X) :=
  {x | ∀ j, x j ∈ A}

theorem tripleEvent_mono {X : Type*} {A B : Set X} (h : A ⊆ B) :
    tripleEvent A ⊆ tripleEvent B := fun _ hx j => h (hx j)

theorem tripleEvent_closed {X : Type*} [TopologicalSpace X] {B : Set X} (h : IsClosed B) :
    IsClosed (tripleEvent B) := by
  rw [show tripleEvent B = ⋂ j : Fin 3, (fun x : Fin 3 → X => x j) ⁻¹' B from Set.ofPred_forall _]
  exact isClosed_iInter fun _ => h.preimage (continuous_apply _)

theorem tripleEvent_bound {X : Type*} [MeasurableSpace X]
    (ν : Measure (Fin 3 → X)) [IsFiniteMeasure ν] (μ : Measure X)
    (hμ : ∀ j, ν.map (fun x => x j) = μ)
    {A B K : Set X} (hK : K ⊆ A) (hBK : MeasurableSet (B \ K)) :
    ν.real (tripleEvent B) ≤ ν.real (tripleEvent A) + 3 * μ.real (B \ K) := by
  classical
  let D (j : Fin 3) := (fun x : Fin 3 → X => x j) ⁻¹' (B \ K)
  have hD : tripleEvent B ⊆ tripleEvent A ∪ ⋃ j, D j := by
    intro x hx
    by_cases h : x ∈ tripleEvent A
    · exact Or.inl h
    · right
      obtain ⟨j,hj⟩ := not_forall.mp h
      exact mem_iUnion.mpr ⟨j,hx j,fun h => hj (hK h)⟩
  calc
    _ ≤ ν.real (tripleEvent A ∪ ⋃ j, D j) := measureReal_mono hD
    _ ≤ ν.real (tripleEvent A) + ν.real (⋃ j, D j) := measureReal_union_le _ _
    _ ≤ _ := by
      apply add_le_add_right
      refine (measureReal_iUnion_fintype_le _).trans_eq ?_
      have he (j : Fin 3) : ν.real (D j) = μ.real (B \ K) := by
        rw [← map_measureReal_apply (measurable_pi_apply j) hBK,hμ j]
      simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      norm_num

/-- Transfer a dimension-uniform finite same-set bound through convergence
in distribution. Compact inner approximation and open outer approximation
avoid any assumption that the original measurable set is a continuity set. -/
theorem weakLimit_counting_bound
    {X : Type*} [TopologicalSpace X] [T2Space X] [RegularSpace X]
    [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
    [OpensMeasurableSpace (Fin 3 → X)] [HasOuterApproxClosed (Fin 3 → X)]
    (νs : ℕ → ProbabilityMeasure (Fin 3 → X)) (ν : ProbabilityMeasure (Fin 3 → X))
    (μ : ProbabilityMeasure X)
    [Measure.InnerRegularCompactLTTop (μ : Measure X)] [Measure.OuterRegular (μ : Measure X)]
    (hν : Tendsto νs atTop (𝓝 ν)) (hμ : ∀ j, ν.map (fun x => x j) = μ)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hCount : ∀ C : Set X, MeasurableSet C → ∀ᶠ n in atTop,
      ENNReal.ofReal (α/2) ≤ ((νs n).map (fun x => x 0) : Measure X) C →
      ENNReal.ofReal β ≤ (νs n : Measure (Fin 3 → X)) (tripleEvent C))
    (A : Set X) (hA : MeasurableSet A) (hDense : α ≤ (μ : Measure X).real A) :
    β/2 ≤ (ν : Measure (Fin 3 → X)).real (tripleEvent A) := by
  let e := min (α/4) (β/6)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have he' : ENNReal.ofReal e ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr he)
  obtain ⟨K,hKA,hK,hKe⟩ := hA.exists_isCompact_sdiff_lt (μ := (μ : Measure X)) (measure_ne_top _ _) he'
  obtain ⟨U,hKU,hU,_,hUe⟩ := hK.isClosed.measurableSet.exists_isOpen_sdiff_lt
    (μ := (μ : Measure X)) (measure_ne_top _ _) he'
  obtain ⟨V,hV,hKV,hVU⟩ := hK.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hKU)
  have hK' : α/2 < (μ : Measure X).real K := by
    have h := measureReal_inter_add_sdiff (μ := (μ : Measure X)) (s := A) hK.isClosed.measurableSet
    rw [inter_eq_right.mpr hKA] at h
    have hδ := (ENNReal.toReal_lt_toReal (measure_ne_top (μ : Measure X) _) ENNReal.ofReal_ne_top).mpr hKe
    rw [ENNReal.toReal_ofReal he.le] at hδ
    change (μ : Measure X).real (A \ K) < e at hδ
    have heα : e ≤ α/4 := min_le_left _ _
    linarith
  have hV' : ENNReal.ofReal (α/2) < (μ : Measure X) V := by
    have hPosK : 0 < (μ : Measure X).real K := (half_pos hα).trans hK'
    have ht := (ENNReal.ofReal_lt_ofReal_iff hPosK).mpr hK'
    change ENNReal.ofReal (α / 2) < ENNReal.ofReal (((μ : Measure X) K).toReal) at ht
    rw [ENNReal.ofReal_toReal (measure_ne_top (μ : Measure X) K)] at ht
    exact ht.trans_le (measure_mono hKV)
  have hMarg := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ ν hν (continuous_apply (0 : Fin 3))
  rw [hμ 0] at hMarg
  have hLarge := eventually_lt_of_lt_liminf
    (hV'.trans_le (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hMarg hV))
  have hβL : ENNReal.ofReal β ≤ atTop.limsup
      (fun n => (νs n : Measure (Fin 3 → X)) (tripleEvent (closure V))) := by
    apply le_limsup_of_frequently_le
    · apply Filter.Eventually.frequently
      filter_upwards [hLarge,hCount V hV.measurableSet] with n hn hh
      exact (hh hn.le).trans (measure_mono (tripleEvent_mono subset_closure))
    · exact ⟨∞,.of_forall fun _ => le_top⟩
  have hβC := hβL.trans (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν
    (tripleEvent_closed isClosed_closure))
  have hβCr := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top (ν : Measure (Fin 3 → X)) (tripleEvent (closure V)))).mpr hβC
  rw [ENNReal.toReal_ofReal hβ.le] at hβCr
  have hErr := tripleEvent_bound (ν : Measure (Fin 3 → X)) (μ : Measure X)
    (fun j => congrArg ProbabilityMeasure.toMeasure (hμ j)) hKA
      (isClosed_closure.measurableSet.diff hK.isClosed.measurableSet : MeasurableSet (closure V \ K))
  have hδ := (ENNReal.toReal_lt_toReal (measure_ne_top (μ : Measure X) _) ENNReal.ofReal_ne_top).mpr hUe
  rw [ENNReal.toReal_ofReal he.le] at hδ
  have hErr' : (μ : Measure X).real (closure V \ K) ≤ (μ : Measure X).real (U \ K) :=
    measureReal_mono (sdiff_subset_sdiff_left hVU)
  change (μ : Measure X).real (U \ K) < e at hδ
  change β ≤ (ν : Measure (Fin 3 → X)).real (tripleEvent (closure V)) at hβCr
  have heβ : e ≤ β/6 := min_le_right _ _
  linarith

#print axioms weakLimit_counting_bound
end Green17.GaussianCounting
