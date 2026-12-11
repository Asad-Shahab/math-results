module
public import Green17.CascadePhaseObservation

public section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement

variable (N : ℕ → ℕ) (U : Ultrafilter ℕ)
variable (mark : ∀ i, TWord (N i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel N)
local notation "WJ" => CascadeWitnessIndex U N mark ε hε base
local notation "K" => PhaseObservationIndex WJ × Fin 3
local notation "A" => cascadePhaseArray N U mark ε hε base
variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))
local notation "Φ" => CascadeCompPhase N U mark ε hε base r
local notation "S" => (Φ × (Fin 3 → Bool)) × (K → ℂ)
local notation "P" => ternaryPhaseSupport

@[expose] noncomputable def boundedPhaseApproxDist {α : Type*} (j : α) (a : Fin 3)
    (d : ℕ) (z : PhaseObservationIndex α × Fin 3 → ℂ) : ℝ :=
  min 1 (dist (z (.inl (.inr j),a)) (z (.inr (j,d),a)))

theorem continuous_boundedPhaseApproxDist {α : Type*} (j : α) (a : Fin 3) (d : ℕ) :
    Continuous (boundedPhaseApproxDist j a d) := by
  unfold boundedPhaseApproxDist
  fun_prop

theorem cascadeBoundedPhaseApproxDist_limit
    (ν : ProbabilityMeasure S)
    (hν : Tendsto (cascadeJointEmpirical N U mark ε hε base r) (U : Filter ℕ) (𝓝 ν))
    (j : WJ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d (a : Fin 3),
      (∫ z : S, boundedPhaseApproxDist j a d z.2 ∂(ν : Measure S)) ≤
        Real.sqrt (((2*Real.pi)^2*B)/((d : ℝ)+1)) := by
  obtain ⟨B,hB,hE⟩ := boundedPhaseFamily_eventually_energy U A r j
  refine ⟨B,hB,?_⟩
  intro d a
  let f : S → ℝ := fun z => boundedPhaseApproxDist j a d z.2
  have hfc : Continuous f := (continuous_boundedPhaseApproxDist j a d).comp continuous_snd
  have hf0 (z : S) : 0 ≤ f z := le_min zero_le_one dist_nonneg
  have hf1 (z : S) : f z ≤ 1 := min_le_left _ _
  let g : BoundedContinuousFunction S ℝ := ⟨⟨f,hfc⟩,⟨2,fun x y => by
    change dist (f x) (f y) ≤ 2
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hf0 x,hf1 x,hf0 y,hf1 y]⟩⟩
  have hT := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν g
  refine le_of_tendsto hT ?_
  filter_upwards [hE] with n hn
  let μ : Measure P := ternaryPhaseProbability
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (ternaryPhaseProbability : Measure P))
  let p := boundedWitnessPhase U A r j n
  let w := tensorWordMass (n := N n) ternaryNoiseWeight
  let E := fun x => dist (p x) (ternaryDegreeProject d p x)
  change (∫ z, f z ∂((Measure.pi fun _ : Fin (N n) => μ).map
    (cascadeJointObservation N U mark ε hε base r n))) ≤ _
  rw [integral_map (measurable_of_finite _).aemeasurable hfc.measurable.aestronglyMeasurable,
    finitePi_integral_eq_weight_sum μ]
  have he : (fun x : Fin (N n) → P => f (cascadeJointObservation N U mark ε hε base r n x)) =
      fun x => (min 1 ∘ E) (fun i => (x i).val a) := by
    funext x
    rfl
  have hp : (∑ x : Fin (N n) → P, coordinateProductWeight (fun _ d => μ.real {d}) x *
      f (cascadeJointObservation N U mark ε hε base r n x)) =
      ∑ x, w x * min 1 (E x) :=
    weighted_role_pullback μ (fun x : P => x.val a) (ternaryPhaseProbability_uniform_role a) (min 1 ∘ E)
  calc
    _ = ∑ x, w x * min 1 (E x) := hp
    _ ≤ ∑ x, w x * E x := Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (min_le_right _ _) ((ternaryWordMass_mem (N n)).1 x)
    _ ≤ Real.sqrt (∑ x, w x * (E x)^2) :=
      weighted_mean_le_sqrt_second w E (ternaryWordMass_mem (N n)).1 (ternaryWordMass_mem (N n)).2
    _ ≤ _ := by
      apply Real.sqrt_le_sqrt
      simp only [E,dist_eq_norm]
      have hAnchor := boundedWitnessPhase_anchor U A r (fun a => phaseWitnessArray_anchor _ a) j
      refine (ternaryCircle_phase_l2_projection_error
        (fun i a' => boundedPhaseFamily U A r j a' n i) 0
        (fun i => congrFun (congrFun hAnchor n) i) d).trans ?_

      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (sq_nonneg _)) (by positivity)

#print axioms cascadeBoundedPhaseApproxDist_limit
end Green17.PhaseHaar
