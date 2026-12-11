module
public import Green17.PhaseProjectionApproximation
public import Green17.CharacteristicWitnessLaw
public import Green17.TernaryScores

/-! The full support atom measure for ternary phase-feature modeling. -/
public section
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17 MeasureTheory CharacteristicRefinement

@[expose] def ternaryPhaseSupport : Set (Fin 3 → Fin 3) :=
  {x | ternaryAtomSupport (x 0) (x 1) (x 2)}

instance : DecidablePred (· ∈ ternaryPhaseSupport) :=
  fun x => inferInstanceAs (Decidable (ternaryAtomSupport (x 0) (x 1) (x 2)))

@[expose] def ternaryPhaseSupportEquiv : TernaryAtom ≃ ternaryPhaseSupport where
  toFun t := ⟨fun j => ternaryRole j t, by
    rcases t with ⟨x,b⟩
    cases b <;> simp [ternaryPhaseSupport,ternaryAtomSupport,ternaryRole]⟩
  invFun x := (x.val 0,decide (x.val 1 ≠ x.val 0))
  left_inv t := by
    rcases t with ⟨x,b⟩
    cases b <;> fin_cases x <;> decide
  right_inv x := by
    apply Subtype.ext
    funext j
    have h : ternaryAtomSupport (x.val 0) (x.val 1) (x.val 2) := x.property
    rcases h with ⟨hy,hz⟩ | ⟨hy,hz⟩
    · fin_cases j <;> simp [ternaryRole,hy,hz]
    · fin_cases j <;> simp [ternaryRole,hy,hz]

@[expose] noncomputable def ternaryPhaseProbability : ProbabilityMeasure ternaryPhaseSupport :=
  empiricalProbability ternaryWeight ternaryWeight_nonneg sum_ternaryWeight ternaryPhaseSupportEquiv

theorem ternaryPhaseProbability_atom (t : ternaryPhaseSupport) :
    (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {t} = 1/6 := by
  rcases ternaryPhaseSupportEquiv.surjective t with ⟨a,rfl⟩
  unfold ternaryPhaseProbability Measure.real
  rw [empiricalProbability_toReal _ _ _ _ (measurableSet_singleton _)]
  simp only [Set.mem_singleton_iff,ternaryPhaseSupportEquiv.injective.eq_iff,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,ternaryWeight]

theorem ternaryPhaseProbability_full_support (t : ternaryPhaseSupport) :
    0 < (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {t} := by
  rw [ternaryPhaseProbability_atom]
  norm_num

theorem ternaryPhaseProbability_uniform_role (j a : Fin 3) :
    (∑ t : ternaryPhaseSupport, if t.val j = a then
      (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {t} else 0) =
      ternaryNoiseWeight a := by
  simp only [ternaryPhaseProbability_atom]
  have H : (∑ t : ternaryPhaseSupport, if t.val j = a then (1/6 : ℝ) else 0) =
      ∑ u : TernaryAtom, if ternaryRole j u = a then (1/6 : ℝ) else 0 := by
    apply Fintype.sum_equiv ternaryPhaseSupportEquiv.symm
    intro x
    have h : ternaryRole j (ternaryPhaseSupportEquiv.symm x) = x.val j :=
      congrArg (fun t : ternaryPhaseSupport => t.val j) (ternaryPhaseSupportEquiv.apply_symm_apply x)
    rw [h]
  rw [H,Fintype.sum_prod_type]
  fin_cases j <;> fin_cases a <;> norm_num [Fin.sum_univ_three, Fintype.sum_bool,
    ternaryRole,ternaryNoiseWeight]

#print axioms ternaryPhaseProbability_uniform_role
end Green17.PhaseHaar
