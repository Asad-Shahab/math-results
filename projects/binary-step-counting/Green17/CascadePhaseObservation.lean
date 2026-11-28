module
public import Green17.CharacteristicCascadeCells
public import Green17.PhaseWitnessFactorization
public import Green17.EncodedComplexWitnesses
public import Green17.FiniteAtomEmpiricalMeasure

public section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement

variable (N : ℕ → ℕ) (U : Ultrafilter ℕ)
variable (mark : ∀ i, TWord (N i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel N)
local notation "J" => CascadeWitnessIndex U N mark ε hε base
local notation "D" => cascadeWitnessData U N mark ε hε base
local notation "T" => characteristicCascadeStep U N mark ε hε base

@[expose] noncomputable def cascadePolynomial (j : J) (n : ℕ) : TWord (N n) → ℂ :=
  ternaryDegreeProject (T j.1).D
    (cappedComplexObservation (fun _ => tensorWordMass ternaryNoiseWeight) (fun j : J => (D j).poly) j n)

@[expose] noncomputable def cascadePhaseArray (j : J) : Fin 3 → ScalarPhaseArray N :=
  phaseWitnessArray (fun j : J => (D j).phase) j

theorem cascadePolynomial_eventually_eq (j : J) :
    ∀ᶠ n in (U : Filter ℕ), cascadePolynomial N U mark ε hε base j n = (D j).poly n := by
  have hE : ∀ᶠ n in (U : Filter ℕ), CharacteristicQuantization.energy
      (tensorWordMass ternaryNoiseWeight) ((D j).poly n) ≤ 1 := by
    filter_upwards [(D j).good] with n hn
    simpa only [CharacteristicQuantization.energy,norm_mul,wordProductTest,norm_prod,
      ((D j).phase n).property,Finset.prod_const_one,mul_one] using hn.2.2
  have H := cappedComplexObservation_eventually_eq (fun _ => tensorWordMass ternaryNoiseWeight)
      (fun j : J => (D j).poly) j hE
  filter_upwards [H,(D j).good] with n he hn
  unfold cascadePolynomial
  rw [he]
  exact ternaryDegreeProject_eq_of_high_zero _ _ hn.2.1

theorem cascadePolynomial_high_zero (j : J) (n : ℕ) (k : TWord (N n))
    (hk : (T j.1).D < ternaryWordDegree k) :
    complexTernaryCoeff (cascadePolynomial N U mark ε hε base j n) k = 0 :=
  ternaryDegreeProject_high_zero _ _ _ hk

theorem cascadePolynomial_energy (j : J) (n : ℕ) :
    CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight)
      (cascadePolynomial N U mark ε hε base j n) ≤ 1 :=
  (ternaryDegreeProject_energy_le _ _).trans (cappedComplexObservation_energy
    (fun _ => tensorWordMass ternaryNoiseWeight) (fun j : J => (D j).poly) j n)

local notation "A" => cascadePhaseArray N U mark ε hε base
variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))
local notation "F" => complementPhaseInclusion U A r
local notation "P" => ternaryPhaseSupport

/-- The exact coordinates are the polynomial, the bounded phase, and
all degree truncations of the bounded phase, kept separate. -/
abbrev PhaseObservationIndex (W : Type*) := (W ⊕ W) ⊕ (W × ℕ)

@[expose] noncomputable def cascadeObservation (t : PhaseObservationIndex J) (n : ℕ) :
    TWord (N n) → ℂ :=
  match t with
  | .inl (.inl j) => cascadePolynomial N U mark ε hε base j n
  | .inl (.inr j) => boundedWitnessPhase U A r j n
  | .inr (j,d) => ternaryDegreeProject d (boundedWitnessPhase U A r j n)

@[expose] noncomputable def cascadeObservationDegree (t : PhaseObservationIndex J) : ℕ :=
  match t with
  | .inl (.inl j) => (T j.1).D
  | .inl (.inr _) => 0
  | .inr (_,d) => d

theorem boundedWitnessPhase_energy (j : J) (n : ℕ) :
    CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight)
      (boundedWitnessPhase U A r j n) = 1 := by
  unfold CharacteristicQuantization.energy
  simpa only [boundedWitnessPhase_norm,one_pow,mul_one] using (ternaryWordMass_mem (N n)).2

theorem cascadeObservation_energy (t : PhaseObservationIndex J) (n : ℕ) :
    CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight)
      (cascadeObservation N U mark ε hε base r t n) ≤ 1 := by
  rcases t with (j | j) | ⟨j,d⟩
  · exact cascadePolynomial_energy N U mark ε hε base j n
  · exact (boundedWitnessPhase_energy N U mark ε hε base r j n).le
  · exact (ternaryDegreeProject_energy_le d _).trans
      (boundedWitnessPhase_energy N U mark ε hε base r j n).le

noncomputable abbrev CascadeCompPhase := phaseDual (phaseResonance F P)

@[expose] noncomputable def cascadeJointObservation
    (n : ℕ) (x : Fin (N n) → P) :
    (CascadeCompPhase N U mark ε hε base r × (Fin 3 → Bool)) ×
      (PhaseObservationIndex J × Fin 3 → ℂ) :=
  ((wordPhase F P n x, fun j => mark n (fun i => (x i).val j)),
    fun t => cascadeObservation N U mark ε hε base r t.1 n (fun i => (x i).val t.2))

@[expose] noncomputable def cascadeJointEmpirical (n : ℕ) : ProbabilityMeasure
    ((CascadeCompPhase N U mark ε hε base r × (Fin 3 → Bool)) × (PhaseObservationIndex J × Fin 3 → ℂ)) :=
  ⟨(Measure.pi fun _ : Fin (N n) => (ternaryPhaseProbability : Measure P)).map
    (cascadeJointObservation N U mark ε hε base r n),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance⟩

theorem exists_cascadeJointLimit : ∃ ν : ProbabilityMeasure
    ((CascadeCompPhase N U mark ε hε base r × (Fin 3 → Bool)) × (PhaseObservationIndex J × Fin 3 → ℂ)),
    Tendsto (cascadeJointEmpirical N U mark ε hε base r) (U : Filter ℕ) (𝓝 ν) := by
  classical
  let μ : Measure P := ternaryPhaseProbability
  haveI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (ternaryPhaseProbability : Measure P))
  let w n := coordinateProductWeight (fun (_ : Fin (N n)) p => μ.real {p})
  let Y := cascadeJointObservation N U mark ε hε base r
  let B n x := (Y n x).1
  let V (t : PhaseObservationIndex J × Fin 3) n x := (Y n x).2 t
  have hV (t) (n) : CharacteristicQuantization.energy (w n) (V t n) ≤ 1 := by
    unfold CharacteristicQuantization.energy
    change (∑ x, w n x * ‖cascadeObservation N U mark ε hε base r t.1 n
      (fun i => (x i).val t.2)‖^2) ≤ 1
    exact (weighted_role_pullback μ (fun x : P => x.val t.2)
      (ternaryPhaseProbability_uniform_role t.2)
      (fun u => ‖cascadeObservation N U mark ε hε base r t.1 n u‖^2)).le.trans
      (cascadeObservation_energy N U mark ε hε base r t.1 n)
  obtain ⟨ν,hν⟩ := exists_countable_capped_complex_observation_law U w
    (fun _ _ => Finset.prod_nonneg fun _ _ => measureReal_nonneg)
    (fun _ => finitePi_weight_total μ) B V
  refine ⟨ν,hν.congr' (.of_forall fun n => ?_)⟩
  apply Subtype.ext
  change _ = (Measure.pi fun _ : Fin (N n) => μ).map (Y n)
  have hEq : (fun x => (B n x, fun t => cappedComplexObservation w V t n x)) = Y n := by
    funext x
    apply Prod.ext
    · rfl
    · funext t
      simp [cappedComplexObservation,hV,B,V]
  rw [hEq]
  exact finiteWordEmpirical_apply_eq_measure_map μ (N n) (Y n)

#print axioms exists_cascadeJointLimit
end Green17.PhaseHaar
