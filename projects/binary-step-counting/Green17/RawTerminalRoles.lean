module
public import Green17.InfiniteRawPrefix

public section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.PrefixHitting

@[expose] def rawRole (j : Fin 3) (x : ternaryPhaseSupport) : Fin 3 := x.val j

theorem measurable_rawRole (j : Fin 3) : Measurable (rawRole j) := measurable_of_finite _

theorem rawRole_atomMass (j a : Fin 3) :
    ((ternaryPhaseProbability : Measure ternaryPhaseSupport).map (rawRole j)).real {a} =
      ternaryNoiseWeight a := by
  rw [map_measureReal_apply (measurable_rawRole j) (measurableSet_singleton _)]
  classical
  let s := Finset.univ.filter (fun x : ternaryPhaseSupport => rawRole j x = a)
  have he : (s : Set ternaryPhaseSupport) = rawRole j ⁻¹' {a} := by
    ext x
    simp [s]
  rw [← he, ← sum_measureReal_singleton]
  unfold s
  rw [Finset.sum_filter]
  exact ternaryPhaseProbability_uniform_role j a

@[expose] noncomputable def rawSingleMarginal :=
  (ternaryPhaseProbability : Measure ternaryPhaseSupport).map (rawRole 0)

instance : IsProbabilityMeasure rawSingleMarginal :=
  (Measure.isProbabilityMeasure_map_iff (measurable_rawRole 0).aemeasurable).mpr inferInstance

theorem rawRole_sameMarginal (j : Fin 3) :
    (ternaryPhaseProbability : Measure ternaryPhaseSupport).map (rawRole j) = rawSingleMarginal := by
  apply MeasureTheory.ext_iff_measureReal_singleton.mpr
  intro a
  simp only [rawSingleMarginal,rawRole_atomMass]

@[expose] def rawWordRole (j : Fin 3) (x : ℕ → ternaryPhaseSupport) (i : ℕ) : Fin 3 := rawRole j (x i)

theorem measurable_rawWordRole (j : Fin 3) : Measurable (rawWordRole j) :=
  Measurable.of_eval fun i => (measurable_rawRole j).comp (measurable_pi_apply i)

@[expose] noncomputable def rawJointWordLaw : Measure (ℕ → ternaryPhaseSupport) :=
  Measure.infinitePi (fun _ : ℕ => (ternaryPhaseProbability : Measure ternaryPhaseSupport))

@[expose] noncomputable def rawMarginalWordLaw : Measure (ℕ → Fin 3) :=
  Measure.infinitePi (fun _ : ℕ => rawSingleMarginal)

instance : IsProbabilityMeasure rawJointWordLaw := inferInstanceAs
  (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => (ternaryPhaseProbability : Measure ternaryPhaseSupport)))
instance : IsProbabilityMeasure rawMarginalWordLaw := inferInstanceAs
  (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => rawSingleMarginal))

theorem measurePreserving_rawWordRole (j : Fin 3) :
    MeasurePreserving (rawWordRole j) rawJointWordLaw rawMarginalWordLaw := by
  refine ⟨measurable_rawWordRole j,?_⟩
  unfold rawWordRole rawJointWordLaw rawMarginalWordLaw
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_rawRole j)]
  simp_rw [rawRole_sameMarginal]

#print axioms measurePreserving_rawWordRole
end Green17.PhaseHaar
