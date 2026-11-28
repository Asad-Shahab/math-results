module
public import Green17.FiniteAtomEmpiricalMeasure

public section
open MeasureTheory Set
open scoped Topology ENNReal BigOperators
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement

/-- The counting experiment stores a path label before its left endpoint.
The progression support itself stores the endpoint first. -/
@[expose] def progressionCountingRole : Fin 3 ≃ Fin 3 := Equiv.swap 0 1

@[expose] def supportCountingTriple {n : ℕ} (x : Fin n → ternaryPhaseSupport) :
    EmpiricalTernaryTriple n :=
  (fun i => (x i).val 1,fun i => (x i).val 0,fun i => (x i).val 2)

theorem supportCountingTriple_injective {n : ℕ} :
    Function.Injective (supportCountingTriple (n := n)) := by
  intro x y h
  funext i
  apply Subtype.ext
  funext j
  fin_cases j
  · exact congrFun (congrArg (fun z : EmpiricalTernaryTriple n => z.2.1) h) i
  · exact congrFun (congrArg (fun z : EmpiricalTernaryTriple n => z.1) h) i
  · exact congrFun (congrArg (fun z : EmpiricalTernaryTriple n => z.2.2) h) i

theorem supportCountingTriple_mem_range_iff {n : ℕ} (z : EmpiricalTernaryTriple n) :
    z ∈ Set.range (supportCountingTriple (n := n)) ↔
      ∀ i, ternaryAtomSupport (z.2.1 i) (z.1 i) (z.2.2 i) := by
  constructor
  · rintro ⟨x,rfl⟩ i
    exact (x i).property
  · intro h
    let x (i : Fin n) : ternaryPhaseSupport := ⟨![z.2.1 i,z.1 i,z.2.2 i],h i⟩
    refine ⟨x,?_⟩
    rfl

theorem ternarySupportWords_countingTriple_law (n : ℕ) :
    (Measure.pi fun _ : Fin n => (ternaryPhaseProbability : Measure ternaryPhaseSupport)).map
      supportCountingTriple =
    (empiricalProbability empiricalTernaryWeight empiricalTernaryWeight_nonneg
      (empiricalTernaryWeight_total n) id : Measure (EmpiricalTernaryTriple n)) := by
  classical
  apply MeasureTheory.ext_iff_measureReal_singleton.mpr
  intro z
  let μ := Measure.pi fun _ : Fin n => (ternaryPhaseProbability : Measure ternaryPhaseSupport)
  let L : EmpiricalTernaryTriple n → ℝ := empiricalTernaryWeight
  rw [map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton _)]
  change μ.real (supportCountingTriple ⁻¹' {z}) =
    ((empiricalProbability empiricalTernaryWeight empiricalTernaryWeight_nonneg
      (empiricalTernaryWeight_total n) id : Measure (EmpiricalTernaryTriple n)) {z}).toReal
  rw [empiricalProbability_toReal _ _ _ _ (measurableSet_singleton _)]
  simp only [id,mem_singleton_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  by_cases h : ∀ i, ternaryAtomSupport (z.2.1 i) (z.1 i) (z.2.2 i)
  · obtain ⟨w,rfl⟩ := (supportCountingTriple_mem_range_iff z).mpr h
    rw [show supportCountingTriple ⁻¹' {supportCountingTriple w} = {w} from
      by ext x; exact supportCountingTriple_injective.eq_iff]
    change ((Measure.pi fun _ : Fin n => (ternaryPhaseProbability : Measure ternaryPhaseSupport)) {w}).toReal = _
    rw [Measure.pi_singleton,ENNReal.toReal_prod]
    simp only [empiricalTernaryWeight,productAtomMass]
    apply Finset.prod_congr rfl
    intro i _
    rw [ternaryBaseMass,ite_eq_left (h i)]
    exact ternaryPhaseProbability_atom (w i)
  · have hpre : supportCountingTriple ⁻¹' {z} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact h ((supportCountingTriple_mem_range_iff z).mp ⟨x,hx⟩)
    rw [hpre,measureReal_empty]
    push Not at h
    obtain ⟨i,hi⟩ := h
    unfold empiricalTernaryWeight productAtomMass
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact if_neg hi

theorem ternarySupportWords_push_counting (n : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (B : TWord n → Ω) :
    (Measure.pi fun _ : Fin n => (ternaryPhaseProbability : Measure ternaryPhaseSupport)).map
      (fun x j => B (fun i => (x i).val (progressionCountingRole j))) =
      (tripleEmpiricalProbability B : Measure (Fin 3 → Ω)) := by
  let q (z : EmpiricalTernaryTriple n) := roleWord (B z.1) (B z.2.1) (B z.2.2)
  have he : (fun (x : Fin n → ternaryPhaseSupport) (j : Fin 3) =>
        B (fun i => (x i).val (progressionCountingRole j))) = q ∘ supportCountingTriple := by
    funext x j
    fin_cases j <;> rfl
  rw [he,← Measure.map_map (measurable_of_finite q) (measurable_of_finite supportCountingTriple),
    ternarySupportWords_countingTriple_law]
  exact congrArg ProbabilityMeasure.toMeasure
    (empiricalProbability_map _ _ _ id q (measurable_of_finite _))

#print axioms ternarySupportWords_push_counting
end Green17.PhaseHaar
