module
public import Green17.OriginalCatalogueHitting
public import Green17.ResidualCatalogueAdmissible
public import Green17.JointHybridTerminalRead

public section
open Filter MeasureTheory ProbabilityTheory
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

variable {G B L : Type*} [AddCommGroup G] [Countable G] [AddCommGroup B]
variable (F : G →+ (L → B)) (P : Set (Fin 3 → L))

@[expose] noncomputable def phaseResidualRole (j : Fin 3) :
    ProductTerminalJoint F P → PhaseMargin (G := G) × ResidualWord false :=
  fun x => (phaseRole F P j x.1.1,fullTernaryTerminalRead j (x.1.2,x.2))

theorem measurable_phaseResidualRole (j : Fin 3) :
    Measurable (phaseResidualRole F P j) :=
  ((continuous_pullbackPhase _ _ _ _).measurable.comp (measurable_fst.comp measurable_fst)).prodMk
    (((measurable_coordinateRelabel _).comp (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_rawWordRole _).comp measurable_snd))

@[expose] def residualCatalogueObserve :
    ProductTerminalObservation (G := G) (K := GlobalResidualLabel) →
        PhaseMargin (G := G) × ResidualWord false :=
  fun x => (x.1.1,(fun n => x.1.2 (.inr (.inr (residualKeyAt n)))),x.2)

theorem measurable_residualCatalogueObserve :
    Measurable (residualCatalogueObserve (G := G)) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((Measurable.of_eval fun n =>
      (measurable_pi_apply (.inr (.inr (residualKeyAt n)) : GlobalResidualLabel)).comp
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd)

set_option maxHeartbeats 950000 in
/-- A single measurable readout used in every role has positive three-fold
hitting in the exact joint phase and ternary residual feature law whenever
it has positive marginal probability. -/
theorem phaseResidual_sameSet
    (hF : Function.Injective F) (hP : ∀ s, (fun _ => s) ∈ P)
    (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (d : ℕ → ℕ → ℕ) (hd : ∀ m k, 0 < d m k)
    (A : ∀ m k, GradeFamilies (FullRoleSpace N) (d m k))
    (hA : ∀ m k, gradeClass _ U _ (A m k) ∈ rolePrimitiveSpace (fun i => Fin (N i)) U (d m k))
    (ξ : ProbabilityMeasure (ℕ → ℝ))
    (hξ : TernaryMixedRoleMarginals (fun i => Fin (N i)) U
      (physicalResidualDegree (J := ℕ) (complementResidualDegree d))
      (physicalResidualCatalogue (fun i => Fin (N i)) U hU (globalPhysicalSite N hN)
        (complementResidualDegree d) (complementResidualFamily N d A)) ξ)
    {T : Type*} [MeasurableSpace T] (f : PhaseMargin (G := G) × ResidualWord false → T)
    (hf : Measurable f) (Q : Set T) (hQ : MeasurableSet Q)
    (hpos : 0 < ((productTerminalJointLaw F P ξ).map (f ∘ phaseResidualRole F P 0)) Q) :
    0 < (productTerminalJointLaw F P ξ) {x | ∀ j, f (phaseResidualRole F P j x) ∈ Q} := by
  let S := fun i => Fin (N i)
  let D := physicalResidualDegree (J := ℕ) (complementResidualDegree d)
  let B := physicalResidualCatalogue S U hU (globalPhysicalSite N hN)
    (complementResidualDegree d) (complementResidualFamily N d A)
  let z : GlobalResidualLabel := .inr (.inl (.inr ()))
  have hz : D z = 1 := rfl
  have hBz : transportGradeFamilies (FullRoleSpace N) hz (B z) = 0 := rfl
  rw [Measure.map_apply (hf.comp (measurable_phaseResidualRole F P 0)) hQ] at hpos
  let Q' := (f ∘ residualCatalogueObserve) ⁻¹' Q
  have hQ' : MeasurableSet Q' := (hf.comp measurable_residualCatalogueObserve) hQ
  exact originalCatalogue_sameSet S U D B F P hU hF hP
    (residualCatalogue_positiveDegrees d hd) (residualCatalogue_primitive N hN U hU d A hA)
    z hz hBz ξ hξ Q' hQ' hpos

#print axioms phaseResidual_sameSet
end Green17.PhaseHaar
