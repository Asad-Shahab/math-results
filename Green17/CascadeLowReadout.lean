module
public import Green17.CascadeLowTerminalLaw
public import Green17.CascadeBoundedPhaseReadout
public import Green17.CascadeMarkedReadout

public section
open Filter MeasureTheory
open scoped Topology
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement

variable (N : ℕ → ℕ) (U : Ultrafilter ℕ)
variable (mark : ∀ i, TWord (N i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel N)
local notation "JW" => CascadeWitnessIndex U N mark ε hε base
local notation "A" => cascadePhaseArray N U mark ε hε base
local notation "K" => PhaseObservationIndex JW × Fin 3
local notation "I" => (LowCascadeIndex JW × Bool) × Fin 3
variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))
local notation "F" => complementPhaseInclusion U A r
local notation "P" => ternaryPhaseSupport
local notation "Φ" => CascadeCompPhase N U mark ε hε base r
local notation "S" => (Φ × (Fin 3 → Bool)) × (K → ℂ)

@[expose] def lowReadComplex {α : Type*}
    (x : ((LowCascadeIndex α × Bool) × Fin 3) → ℝ) (i : LowCascadeIndex α) (a : Fin 3) : ℂ :=
  ⟨x ((i,false),a),x ((i,true),a)⟩

theorem measurable_lowReadComplex {α : Type*} (i : LowCascadeIndex α) (a : Fin 3) :
    Measurable (fun x => lowReadComplex x i a) := by
  have h : Continuous (fun x : ℝ × ℝ => Complex.mk x.1 x.2) := Complex.equivRealProdCLM.symm.continuous
  let q (x : ((LowCascadeIndex α × Bool) × Fin 3) → ℝ) : ℝ × ℝ := (x ((i,false),a),x ((i,true),a))
  have hq : Measurable q := (measurable_pi_apply ((i,false),a)).prodMk (measurable_pi_apply ((i,true),a))
  change Measurable ((fun x : ℝ × ℝ => Complex.mk x.1 x.2) ∘ q)
  exact h.measurable.comp hq

theorem lowReadComplex_read {α : Type*} (x : PhaseObservationIndex α × Fin 3 → ℂ)
    (i : LowCascadeIndex α) (a : Fin 3) :
    lowReadComplex (cascadeLowReal x) i a = x (lowCascadeSlot i,a) := by
  apply Complex.ext <;> rfl

@[expose] noncomputable def cascadeLowReadout (d : JW → ℕ → ℕ)
    (z : Φ × (I → ℝ)) (a : Fin 3) (j : JW) : ℂ :=
  lowReadComplex z.2 (.inl j) (progressionCountingRole a) *
    (witnessPhaseCharacter U A r j (phaseRole F P (progressionCountingRole a) z.1) *
      complexPathLimit (fun m => lowReadComplex z.2 (.inr (j,d j m)) (progressionCountingRole a)))

theorem measurable_cascadeLowReadout (d : JW → ℕ → ℕ) :
    Measurable (cascadeLowReadout N U mark ε hε base r d) := by
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro j
  apply Measurable.mul ((measurable_lowReadComplex _ _).comp measurable_snd)
  apply Measurable.mul
  · exact ((continuous_witnessPhaseCharacter U A r j).comp
      ((continuous_pullbackPhase _ _ _ _).comp continuous_fst)).measurable
  · exact measurable_complexPathLimit.comp (Measurable.of_eval fun m =>
      (measurable_lowReadComplex _ _).comp measurable_snd)

theorem cascadeLowReadout_ae (ν : ProbabilityMeasure S) (d : JW → ℕ → ℕ)
    (hd : ∀ᵐ z : S ∂(ν : Measure S), ∀ (j : JW) (a : Fin 3),
      complexPathLimit (fun m => z.2 (.inr (j,d j m),a)) = z.2 (.inl (.inr j),a)) :
    (cascadeLowReadout N U mark ε hε base r d ∘
      fun z : S => (z.1.1,cascadeLowReal z.2)) =ᵐ[(ν : Measure S)]
      (fun z a => (cascadeMarkedReadout N U mark ε hε base r z a).1) := by
  filter_upwards [hd] with z hz
  funext a j
  simp only [Function.comp_apply,cascadeLowReadout,lowReadComplex_read,lowCascadeSlot,hz]
  rfl

#print axioms cascadeLowReadout_ae
end Green17.PhaseHaar
