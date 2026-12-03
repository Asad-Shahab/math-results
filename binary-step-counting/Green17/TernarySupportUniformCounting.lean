module
public import Green17.FinalCounting
public import Green17.GaussianWeakCountingTransfer

public section
open Filter Set MeasureTheory
open scoped Topology ENNReal BigOperators
namespace Green17.GaussianCounting
open Green17 PhaseHaar CharacteristicRefinement

set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def finiteProgressionMeasure (n : ℕ) : Measure (Fin n → ternaryPhaseSupport) :=
  Measure.pi fun _ => (ternaryPhaseProbability : Measure ternaryPhaseSupport)

instance (n : ℕ) : IsProbabilityMeasure (finiteProgressionMeasure n) := by
  unfold finiteProgressionMeasure
  infer_instance

@[expose] def finiteProgressionRole {n : ℕ} (j : Fin 3) (x : Fin n → ternaryPhaseSupport) : F3 n :=
  fun i => (x i).val j

theorem finiteProgressionRole_map {n : ℕ} (j : Fin 3) :
    (finiteProgressionMeasure n).map (finiteProgressionRole j) =
      Measure.pi (fun _ : Fin n => ternaryRoleMeasure) :=
  jointHybrid_role_row_marginal (fun _ : Fin n => false) j

theorem finiteProgressionRole_density {n : ℕ} (j : Fin 3) (A : Finset (F3 n)) :
    (finiteProgressionMeasure n).real ((finiteProgressionRole j) ⁻¹' ↑A) =
      (A.card : ℝ) / (3 : ℝ)^n := by
  classical
  have hA : MeasurableSet (A : Set (F3 n)) := A.finite_toSet.measurableSet
  rw [← map_measureReal_apply (measurable_of_finite _) hA,finiteProgressionRole_map]
  haveI : IsProbabilityMeasure ternaryRoleMeasure := inferInstance
  have h := finiteWordEmpirical_apply_eq_measure_map ternaryRoleMeasure n (id : F3 n → F3 n)
  have hid : Measure.map (id : F3 n → F3 n) (Measure.pi (fun _ : Fin n => ternaryRoleMeasure)) =
      Measure.pi (fun _ : Fin n => ternaryRoleMeasure) := Measure.map_id
  rw [hid] at h
  rw [← h,Measure.real,empiricalProbability_toReal _ _ _ _ hA]
  have H (x : F3 n) : coordinateProductWeight
      (fun (_ : Fin n) (a : Fin 3) => ternaryRoleMeasure.real {a}) x = tensorWordMass ternaryNoiseWeight x := by
    unfold coordinateProductWeight tensorWordMass
    simp only [ternaryRoleMeasure_atom]
  rw [← markF3_density A]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ A <;> simp [hx,H,markF3]

theorem finiteProgressionRole_sameSet_count {n : ℕ} (A : Finset (F3 n)) :
    (finiteProgressionMeasure n).real {x | ∀ j, finiteProgressionRole j x ∈ A} =
      (numRestrictedAPsWithDiagonal A : ℝ) / (6 : ℝ)^n := by
  let m := markF3 A
  let Q : Set (Fin 3 → Bool) := {z | ∀ j, z j = true}
  have hQ : MeasurableSet Q := by
    rw [show Q = ⋂ j : Fin 3, (fun z : Fin 3 → Bool => z j) ⁻¹' {true} from Set.ofPred_forall _]
    exact MeasurableSet.iInter fun j => measurable_pi_apply j (measurableSet_singleton _)
  let R (x : Fin n → ternaryPhaseSupport) (j : Fin 3) : Bool :=
    m (finiteProgressionRole (progressionCountingRole j) x)
  have hR : Measurable R := measurable_of_finite _
  have hE : {x | ∀ j, finiteProgressionRole j x ∈ A} = R ⁻¹' Q := by
    ext x
    change (∀ j, finiteProgressionRole j x ∈ A) ↔
      (∀ j, m (finiteProgressionRole (progressionCountingRole j) x) = true)
    have H (z : F3 n) : m z = true ↔ z ∈ A := by simp [m,markF3]
    constructor
    · exact fun h j => (H _).mpr (h _)
    · intro h j
      have e := (H _).mp (h (progressionCountingRole.symm j))
      simpa only [Equiv.apply_symm_apply] using e
  rw [hE,← map_measureReal_apply hR hQ]
  change (((Measure.pi fun _ : Fin n => (ternaryPhaseProbability : Measure ternaryPhaseSupport)).map R).real Q) = _
  rw [show (Measure.pi fun _ : Fin n => (ternaryPhaseProbability : Measure ternaryPhaseSupport)).map R =
    (tripleEmpiricalProbability m : Measure (Fin 3 → Bool)) from ternarySupportWords_push_counting n m]
  have ht : (tripleEmpiricalProbability m : Measure (Fin 3 → Bool)).real Q =
      jointTernaryCells m (fun _ => true) := tripleEmpiricalProbability_cell m id _ hQ
  rw [ht]
  exact Complex.ofReal_injective ((selfTernaryCorr_markCells m).symm.trans (selfTernaryCorr_markF3 A))

/-- Green #17 is a dimension-uniform same-set lower bound on the actual
ternary progression measures (with diagonal included). -/
theorem finiteProgressionMeasure_uniform (α : ℝ) (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset (F3 n),
      α ≤ (finiteProgressionMeasure n).real ((finiteProgressionRole 0) ⁻¹' ↑A) →
      β ≤ (finiteProgressionMeasure n).real {x | ∀ j, finiteProgressionRole j x ∈ A} := by
  obtain ⟨β,hβ,H⟩ := diagonalIncludedSupersaturation α hα
  refine ⟨β,hβ,?_⟩
  filter_upwards [H] with n hn A hA
  rw [finiteProgressionRole_density] at hA
  rw [finiteProgressionRole_sameSet_count]
  exact (le_div_iff₀ (by positivity)).mpr (hn A ((le_div_iff₀ (by positivity)).mp hA))

#print axioms finiteProgressionMeasure_uniform
end Green17.GaussianCounting
