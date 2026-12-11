module
public import Green17.CharacteristicJointEmpirical
public import Green17.CharacteristicCascadeCells
public import Green17.CharacteristicModelCellMean

public section
open Filter Set MeasureTheory
open scoped Topology BigOperators
namespace Green17.CharacteristicModel
open Green17 CharacteristicRefinement AtomFreeGrid
open Classical

/-- A joint weak marked limit gives the exact finite stage counting formula.
No pointwise convergence or positive mass for individual cells is required. -/
theorem levelApproximation_of_joint_marked
    {ι : Type} {n : ι → ℕ} {l : Filter ι} [l.NeBot]
    (mark : ∀ i, TWord (n i) → Bool) (C : CharacteristicLevel n)
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [BorelSpace (X × Bool)] [OpensMeasurableSpace (Fin 3 → X × Bool)]
    [HasOuterApproxClosed (X × Bool)] [HasOuterApproxClosed (Fin 3 → X × Bool)]
    [MeasurableSpace C.Cells] [MeasurableSingletonClass C.Cells]
    (obs : ∀ i, TWord (n i) → X) (a : X → C.Cells) (ha : Measurable a)
    (he : ∀ᶠ i in l, ∀ x, a (obs i x) = C.label i x)
    (μ : ProbabilityMeasure (X × Bool)) (ν : ProbabilityMeasure (Fin 3 → X × Bool))
    (hν : Tendsto (fun i => tripleEmpiricalProbability (fun x => (obs i x,mark i x))) l (𝓝 ν))
    (hRole : ∀ j, ν.map (fun z => z j) = μ)
    (hCell : ∀ b : C.Cells, (μ : Measure (X × Bool)) (frontier ((a ∘ Prod.fst) ⁻¹' {b})) = 0) :
    Tendsto (fun i => selfTernaryCorr (levelApproximation mark C i)) l
      (𝓝 (Complex.ofReal (∫ z : Fin 3 → X × Bool,
        modelCellMean μ (a ∘ Prod.fst) (Prod.snd ⁻¹' ({true} : Set Bool)) (a (z 0).1) *
        modelCellMean μ (a ∘ Prod.fst) (Prod.snd ⁻¹' ({true} : Set Bool)) (a (z 1).1) *
        modelCellMean μ (a ∘ Prod.fst) (Prod.snd ⁻¹' ({true} : Set Bool)) (a (z 2).1) ∂(ν : Measure _)))) := by
  let Ω := X × Bool
  let F (i : ι) (x : TWord (n i)) : Ω := (obs i x,mark i x)
  let b : Ω → C.Cells := a ∘ Prod.fst
  have hb : Measurable b := ha.comp measurable_fst
  have hMarg : Tendsto (fun i => empiricalProbability (tensorWordMass ternaryNoiseWeight)
      (ternaryWordMass_mem (n i)).1 (ternaryWordMass_mem (n i)).2 (F i)) l (𝓝 μ) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ ν hν (continuous_apply (0 : Fin 3))
    rw [hRole 0] at h
    exact h.congr' (.of_forall fun i => tripleEmpiricalProbability_role (F i) 0)
  have hEmp : ∀ᶠ i in l, (fun x => b (F i x)) = C.label i := he.mono fun _ hi => funext hi
  let T := tableLimit_of_marked_empirical (fun i => tensorWordMass (n := n i) ternaryNoiseWeight)
    (fun i => (ternaryWordMass_mem (n i)).1) (fun i => (ternaryWordMass_mem (n i)).2)
    F b Prod.snd continuous_snd μ hMarg
      (fun y => (measurableSet_singleton y).preimage hb) hCell
  let T' : TableLimit l (fun i => tensorWordMass (n := n i) ternaryNoiseWeight)
      (fun i x => if mark i x then 1 else 0) C.label := {
    masses := T.masses
    moments := T.moments
    mass_tendsto := fun y => (T.mass_tendsto y).congr' (hEmp.mono fun _ hi => by rw [hi])
    moment_tendsto := fun y => (T.moment_tendsto y).congr' (hEmp.mono fun _ hi => by rw [hi]) }
  let Q (d : Fin 3 → C.Cells) : Set (Fin 3 → Ω) := {z | ∀ j, b (z j) = d j}
  have hQ (d : Fin 3 → C.Cells) : MeasurableSet (Q d) := by
    rw [show Q d = ⋂ j, (fun (z : Fin 3 → Ω) => z j) ⁻¹' (b ⁻¹' {d j}) from Set.ofPred_forall _]
    exact MeasurableSet.iInter fun j => ((measurableSet_singleton _).preimage hb).preimage (measurable_pi_apply j)
  have hn (d : Fin 3 → C.Cells) : (ν : Measure (Fin 3 → Ω)) (frontier (Q d)) = 0 := by
    rw [show Q d = ⋂ j, (fun (z : Fin 3 → Ω) => z j) ⁻¹' (b ⁻¹' {d j}) from Set.ofPred_forall _]
    let E (j : Fin 3) := (fun (z : Fin 3 → Ω) => z j) ⁻¹' (b ⁻¹' {d j})
    change (ν : Measure _) (frontier (⋂ j, E j)) = 0
    rw [show (⋂ j, E j) = ⋂ j ∈ (Finset.univ : Finset (Fin 3)), E j from by simp]
    apply null_frontier_finset_inter
    intro j _
    let p : (Fin 3 → Ω) → Ω := fun z => z j
    have hp : Continuous p := continuous_apply j
    apply measure_mono_null (hp.frontier_preimage_subset _)
    rw [← Measure.map_apply hp.measurable measurableSet_frontier,← ProbabilityMeasure.toMeasure_map ν,
      show ν.map p = μ from hRole j]
    exact hCell _
  have hCount (d : Fin 3 → C.Cells) : Tendsto (fun i => jointTernaryCells (C.label i) d) l
      (𝓝 ((ν : Measure (Fin 3 → Ω)).real (Q d))) := by
    have H := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hν (hn d)
    have H' := (ENNReal.tendsto_toReal (measure_ne_top (ν : Measure (Fin 3 → Ω)) (Q d))).comp H
    apply H'.congr'
    filter_upwards [hEmp] with i hi
    have h := tripleEmpiricalProbability_cell (F i) b d (hQ d)
    rwa [show b ∘ F i = C.label i from hi] at h
  have hMain := levelApproximation_tendsto_indicator_table mark C T' _ hCount
  convert hMain using 2
  congr 1
  have Htab := modelCellMean_three_role_table (μ : Measure Ω) (ν : Measure (Fin 3 → Ω))
    b hb (Prod.snd ⁻¹' ({true} : Set Bool)) (fun z => z 0) (fun z => z 1) (fun z => z 2)
    (measurable_pi_apply _) (measurable_pi_apply _) (measurable_pi_apply _)
  refine Htab.trans ?_
  apply Finset.sum_congr rfl
  intro d _
  have hr : ((fun z : Fin 3 → Ω => roleWord (b (z 0)) (b (z 1)) (b (z 2))) ⁻¹' {d}) = Q d := by
    ext z
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Q,Set.mem_ofPred_eq,funext_iff]
    exact forall_congr' fun j => by fin_cases j <;> rfl
  rw [hr]
  try simp only [T', T, tableLimit_of_marked_empirical, modelCellMean, measureReal_def]
  try rfl

#print axioms levelApproximation_of_joint_marked
end Green17.CharacteristicModel
