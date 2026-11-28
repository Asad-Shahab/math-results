module
public import Green17.CascadePhaseObservation
public import Green17.CountableRealCharacteristicLaw

public section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17 SymmetricChaos CharacteristicRefinement HermiteProduct

variable (N : ℕ → ℕ) (U : Ultrafilter ℕ)
variable (mark : ∀ i, TWord (N i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel N)
local notation "JW" => CascadeWitnessIndex U N mark ε hε base
local notation "K" => PhaseObservationIndex JW × Fin 3
local notation "A" => cascadePhaseArray N U mark ε hε base
variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))
local notation "V" => cascadeObservation N U mark ε hε base r
local notation "Φ" => CascadeCompPhase N U mark ε hε base r
local notation "S" => (Φ × (Fin 3 → Bool)) × (K → ℂ)

abbrev LowCascadeIndex (α : Type*) := α ⊕ (α × ℕ)

@[expose] def lowCascadeSlot {α : Type*} : LowCascadeIndex α → PhaseObservationIndex α
  | .inl j => .inl (.inl j)
  | .inr j => .inr j

@[expose] def cascadeLowComplex {α : Type*} (z : PhaseObservationIndex α × Fin 3 → ℂ)
    (j : LowCascadeIndex α × Fin 3) : ℂ := z (lowCascadeSlot j.1,j.2)

@[expose] def cascadeLowReal {α : Type*} (z : PhaseObservationIndex α × Fin 3 → ℂ)
    (j : (LowCascadeIndex α × Bool) × Fin 3) : ℝ :=
  if j.1.2 then (cascadeLowComplex z (j.1.1,j.2)).im else (cascadeLowComplex z (j.1.1,j.2)).re

theorem continuous_cascadeLowReal {α : Type*} : Continuous (cascadeLowReal (α := α)) := by
  apply continuous_pi
  intro j
  rw [show (fun x => cascadeLowReal x j) = (if j.1.2 then Complex.im else Complex.re) ∘
    (fun x : PhaseObservationIndex α × Fin 3 → ℂ => x (lowCascadeSlot j.1.1,j.2)) from by
      funext x; by_cases h : j.1.2 = true <;> simp [cascadeLowReal,cascadeLowComplex,h]]
  exact (by split <;> fun_prop : Continuous (if j.1.2 then Complex.im else Complex.re)).comp (continuous_apply _)

local notation "I" => (LowCascadeIndex JW × Bool) × Fin 3

set_option maxHeartbeats 2400000 in
/-- The low-degree real evaluations seen in the actual marked compactness
limit coincide exactly with the common Gaussian/raw terminal realization. -/
theorem cascadeLowTerminalLaw_eq
    (hN : ∀ i, 0 < N i) (hU : (U : Filter ℕ) ≤ atTop) (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (ν : ProbabilityMeasure S)
    (hν : Tendsto (cascadeJointEmpirical N U mark ε hε base r) (U : Filter ℕ) (𝓝 ν)) :
    ∃ (B : ∀ m, ℕ → PrimitiveFiniteForm U (LocalComplementSpace N m))
      (ξ : ProbabilityMeasure (ℕ → ℝ))
      (Z : LowCascadeIndex JW × Bool → ResidualWord false → ℝ),
      let p m := fun a => physicalPadForm N U m (B m a)
      let d m := catalogueDegrees U (FullRoleSpace N) (p m)
      let C m := catalogueFamilies U (FullRoleSpace N) (p m)
      TernaryMixedRoleMarginals (fun i => Fin (N i)) U
        (physicalResidualDegree (J := ℕ) (complementResidualDegree d))
        (physicalResidualCatalogue (fun i => Fin (N i)) U hU (globalPhysicalSite N hN)
          (complementResidualDegree d) (complementResidualFamily N d C)) ξ ∧
      (∀ j, Measurable (Z j)) ∧
      (ν : Measure S).map (cascadeLowReal ∘ Prod.snd) =
        (((ξ : Measure (ℕ → ℝ)).prod rawJointWordLaw).map
          (fun (x : JointRawResidualSpace) (j : I) => Z j.1 (fullTernaryTerminalRead j.2 x))) := by
  classical
  let d (j : LowCascadeIndex JW) := cascadeObservationDegree N U mark ε hε base (lowCascadeSlot j)
  let g (j : LowCascadeIndex JW) := V (lowCascadeSlot j)
  have hDegree (j : LowCascadeIndex JW) (i) (k) (h : d j < ternaryWordDegree k) :
      complexTernaryCoeff (g j i) k = 0 := by
    rcases j with j | ⟨j,e⟩
    · exact cascadePolynomial_high_zero N U mark ε hε base j i k h
    · exact ternaryDegreeProject_high_zero e (boundedWitnessPhase U A r j i) k h
  have hE (j : LowCascadeIndex JW) (i) : CharacteristicQuantization.energy
      (tensorWordMass ternaryNoiseWeight) (g j i) ≤ 1 :=
    cascadeObservation_energy N U mark ε hε base r (lowCascadeSlot j) i
  obtain ⟨B,ξ,Z,hξ,hZ,hTest⟩ := exists_originalTernary_terminalLaw N hN U hU hGrow
    (encodedComplexWitnessCoefficients g) (encodedComplexWitnessDegrees d)
    (encodedComplexWitnessCoefficients_high_zero g d hDegree) (fun _ => 1) (fun _ => by norm_num)
    (encodedComplexWitnessCoefficients_energy g hE)
  let Z' (j : LowCascadeIndex JW × Bool) := Z (Encodable.encode j)
  let q : S → (I → ℝ) := cascadeLowReal ∘ Prod.snd
  let Y (x : JointRawResidualSpace) (j : I) := Z' j.1 (fullTernaryTerminalRead j.2 x)
  let η := ((ξ : Measure (ℕ → ℝ)).prod rawJointWordLaw).map Y
  let hq : Continuous q := continuous_cascadeLowReal.comp continuous_snd
  have hμ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ ν hν hq
  refine ⟨B,ξ,Z',hξ,fun j => hZ _,?_⟩
  change (ν.map q).val = η
  apply countableRealLaw_eq_of_characteristic_tendsto _ (ν.map q) η hμ
  intro s β
  let emb : I ↪ ℕ × Fin 3 :=
    ⟨fun j => (Encodable.encode j.1,j.2),fun a b h =>
      Prod.ext (Encodable.encode_injective (congrArg (Prod.fst : ℕ × Fin 3 → ℕ) h)) (congrArg (Prod.snd : ℕ × Fin 3 → Fin 3) h)⟩
  let S' := s.map emb
  let e : s ≃ S' := Finset.equivMap emb s
  let β' : S' → ℝ := β ∘ e.symm
  have ene (j : s) : (e j).val = emb j.val := rfl
  have hβ (j : s) : β' (e j) = β j := by simp [β']
  have hmono := hTest S' β' 1
  have ht₀ : Continuous (fun x : I → ℝ => smoothPhase 1 (∑ j : s, β j * x j.val)) := by
    unfold smoothPhase
    fun_prop
  have H (n : ℕ) : hybridCharacteristic (fun _ : Fin (N n) => false)
      (fun j : S' => encodedComplexWitnessCoefficients g j.val.1 n)
      (fun j : S' => j.val.2) β' 1 =
      ∫ x, smoothPhase 1 (∑ j : s, β j * x j.val)
        ∂(((cascadeJointEmpirical N U mark ε hε base r n).map q : ProbabilityMeasure _) : Measure (I → ℝ)) := by
    change _ = ∫ x, _ ∂(((cascadeJointEmpirical N U mark ε hε base r n) : Measure S).map q)
    rw [integral_map hq.measurable.aemeasurable ht₀.measurable.aestronglyMeasurable]
    rw [show (cascadeJointEmpirical N U mark ε hε base r n : Measure S) =
      (Measure.pi fun _ : Fin (N n) => (ternaryPhaseProbability : Measure ternaryPhaseSupport)).map
        (cascadeJointObservation N U mark ε hε base r n) from rfl]
    have ht : Continuous (fun x : S => smoothPhase 1 (∑ j : s, β j * q x j.val)) := by
      unfold smoothPhase
      fun_prop
    rw [integral_map (measurable_of_finite _).aemeasurable ht.measurable.aestronglyMeasurable]
    unfold hybridCharacteristic
    change (∫ x, _ ∂(Measure.pi fun _ : Fin (N n) => (ternaryPhaseProbability : Measure ternaryPhaseSupport))) =
      ∫ x, _ ∂(Measure.pi fun _ : Fin (N n) => (ternaryPhaseProbability : Measure ternaryPhaseSupport))
    apply integral_congr_ae
    filter_upwards with x
    congr 1
    symm
    apply Fintype.sum_equiv e
    intro j
    rw [hβ,ene]
    change β j * (if j.val.1.2 then (g j.val.1.1 n _).im else (g j.val.1.1 n _).re) =
      β j * jointHybridPolynomial (fun _ : Fin (N n) => false) j.val.2 (encodedComplexWitnessCoefficients g
        (Encodable.encode j.val.1) n) x
    rw [encodedComplexWitnessCoefficients_read]
    rfl
  have hY : Measurable Y := Measurable.of_eval fun j =>
    (hZ _).comp ((measurable_coordinateRelabel _).prodMap measurable_id |>.comp
      (measurable_id.prodMap (measurable_rawWordRole _)))
  have hLim : (∫ x, smoothPhase 1 (∑ j : S',
      β' j * Z j.val.1 (fullTernaryTerminalRead j.val.2 x))
          ∂((ξ : Measure (ℕ → ℝ)).prod rawJointWordLaw)) =
      ∫ x, smoothPhase 1 (∑ j : s, β j * x j.val) ∂η := by
    unfold η
    rw [integral_map hY.aemeasurable ht₀.measurable.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with x
    congr 1
    symm
    apply Fintype.sum_equiv e
    intro j
    rw [hβ,ene]
    rfl
  rw [hLim] at hmono
  exact hmono.congr' (.of_forall H)

#print axioms cascadeLowTerminalLaw_eq
end Green17.PhaseHaar
