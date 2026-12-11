module
public import Green17.CascadePhaseObservation
public import Green17.ExactTernarySupportEmpirical
public import Green17.CharacteristicExactMarkedTables

public section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement

variable (N : ℕ → ℕ) (U : Ultrafilter ℕ)
variable (mark : ∀ i, TWord (N i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel N)
local notation "J" => CascadeWitnessIndex U N mark ε hε base
local notation "K" => PhaseObservationIndex J × Fin 3
local notation "A" => cascadePhaseArray N U mark ε hε base
local notation "W" => cascadeWitnessData U N mark ε hε base
local notation "L" => characteristicCascade U N mark ε hε base
local notation "T" => characteristicCascadeStep U N mark ε hε base

@[expose] noncomputable def modifiedCascadeWitness (n : ℕ) (w : TWord (N n)) (j : J) : ℂ :=
  cascadePolynomial N U mark ε hε base j n w *
    ∏ i, (AddCircle.toCircle (A j (w i) n i) : ℂ)

theorem modifiedCascadeWitness_eventually (j : J) :
    ∀ᶠ n in (U : Filter ℕ), ∀ w, modifiedCascadeWitness N U mark ε hε base n w j = (W j).value n w := by
  filter_upwards [cascadePolynomial_eventually_eq N U mark ε hε base j,(W j).good] with n hN hW w
  unfold modifiedCascadeWitness CharacteristicWitnessData.value wordProductTest
  rw [hN]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact phaseWitnessArray_eval _ j n hW.1 i (w i)

/-- Despite the countably many separate modifications, any specific finite
stage of the cascade still sees the original label on the ultrafilter. -/
theorem modifiedCascadeLabel_eventually (k : ℕ) :
    ∀ᶠ n in (U : Filter ℕ), ∀ w,
      cascadeEvaluate U N mark ε hε base (base.label n w)
        (modifiedCascadeWitness N U mark ε hε base n w) k = (L k).label n w := by
  induction k with
  | zero => exact .of_forall fun _ _ => rfl
  | succ k ih =>
    let Q := T k
    have H : ∀ᶠ n in (U : Filter ℕ), ∀ j : Fin Q.r, ∀ w,
        modifiedCascadeWitness N U mark ε hε base n w ⟨k,j⟩ = (Q.part.witness j).value n w :=
      Filter.eventually_all.mpr fun j => modifiedCascadeWitness_eventually N U mark ε hε base ⟨k,j⟩
    filter_upwards [ih,H] with n hn hW w
    change Q.part.evaluate _ (cascadeEvaluate U N mark ε hε base (base.label n w)
      (modifiedCascadeWitness N U mark ε hε base n w) k) _ = Q.part.label _ (L k).label n w
    rw [hn w,show (fun j : Fin Q.r => modifiedCascadeWitness N U mark ε hε base n w ⟨k,j⟩) =
      (fun j => (Q.part.witness j).value n w) from funext fun j => hW j w]
    exact Q.part.evaluate_empirical _ (L k).label n w

variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))
local notation "F" => complementPhaseInclusion U A r
local notation "P" => ternaryPhaseSupport
local notation "Φ" => CascadeCompPhase N U mark ε hε base r
local notation "S" => (Φ × (Fin 3 → Bool)) × (K → ℂ)

@[expose] noncomputable def cascadeRoleReadout (z : S) (p : Fin 3) (j : J) : ℂ :=
  z.2 (.inl (.inl j),p) *
    (witnessPhaseCharacter U A r j (phaseRole F P p z.1.1) * z.2 (.inl (.inr j),p))

@[expose] noncomputable def cascadeMarkedReadout (z : S) (a : Fin 3) : (J → ℂ) × Bool :=
  (cascadeRoleReadout N U mark ε hε base r z (progressionCountingRole a),
    z.1.2 (progressionCountingRole a))

theorem continuous_cascadeMarkedReadout : Continuous (cascadeMarkedReadout N U mark ε hε base r) := by
  apply continuous_pi
  intro a
  refine (continuous_pi fun j => ?_).prodMk ((continuous_apply _).comp (continuous_snd.comp continuous_fst))
  have hc : Continuous (fun z : S => witnessPhaseCharacter U A r j
      (phaseRole F P (progressionCountingRole a) z.1.1)) :=
    (continuous_witnessPhaseCharacter U A r j).comp
      ((continuous_pullbackPhase _ _ _ _).comp (continuous_fst.comp continuous_fst))
  exact ((continuous_apply _).comp continuous_snd).mul
    (hc.mul ((continuous_apply _).comp continuous_snd))

theorem cascadeMarkedReadout_empirical (n : ℕ) :
    (cascadeJointEmpirical N U mark ε hε base r n).map
      (cascadeMarkedReadout N U mark ε hε base r) =
    tripleEmpiricalProbability (fun w => (modifiedCascadeWitness N U mark ε hε base n w,mark n w)) := by
  let R := cascadeMarkedReadout N U mark ε hε base r
  have hR : Measurable R := (continuous_cascadeMarkedReadout N U mark ε hε base r).measurable
  apply Subtype.ext
  change ((Measure.pi fun _ : Fin (N n) => (ternaryPhaseProbability : Measure P)).map
    (cascadeJointObservation N U mark ε hε base r n)).map R = _
  rw [Measure.map_map hR (measurable_of_finite _)]
  refine Eq.trans ?_ (ternarySupportWords_push_counting (N n)
    (fun w => (modifiedCascadeWitness N U mark ε hε base n w,mark n w)))
  congr 1
  funext x a
  apply Prod.ext
  · funext j
    change cascadeRoleReadout N U mark ε hε base r
      (cascadeJointObservation N U mark ε hε base r n x) (progressionCountingRole a) j = _
    unfold cascadeRoleReadout modifiedCascadeWitness
    change cascadePolynomial N U mark ε hε base j n _ *
      (witnessPhaseCharacter U A r j (phaseRole F P (progressionCountingRole a) (wordPhase F P n x)) *
        boundedWitnessPhase U A r j n _) = _
    rw [← wordPhase_witness_factorization]
  · rfl

theorem cascadeMarkedReadout_tendsto
    (ν : ProbabilityMeasure S)
    (hν : Tendsto (cascadeJointEmpirical N U mark ε hε base r) (U : Filter ℕ) (𝓝 ν)) :
    Tendsto (fun n => tripleEmpiricalProbability (fun w =>
      (modifiedCascadeWitness N U mark ε hε base n w,mark n w))) (U : Filter ℕ)
        (𝓝 (ν.map (cascadeMarkedReadout N U mark ε hε base r))) := by
  apply (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ ν hν
    (continuous_cascadeMarkedReadout N U mark ε hε base r)).congr'
  exact .of_forall (cascadeMarkedReadout_empirical N U mark ε hε base r)

#print axioms cascadeMarkedReadout_tendsto
#print axioms modifiedCascadeLabel_eventually
end Green17.PhaseHaar
