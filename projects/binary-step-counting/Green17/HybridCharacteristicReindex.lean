module
public import Green17.PhysicalSelectiveTests

public section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar

theorem hybridCharacteristic_reindex {n : ℕ} {J : Type*} [Fintype J]
    (b : Fin n → Bool) (e : Equiv.Perm (Fin n))
    (c : J → (Fin n → Fin 3) → ℝ) (role : J → Fin 3) (β : J → ℝ) (t : ℝ) :
    hybridCharacteristic (b ∘ e) (fun j => reindexPhaseCoefficients e (c j)) role β t =
      hybridCharacteristic b c role β t := by
  let p := MeasurableEquiv.piCongrLeft (fun i => JointHybridBlock (b i)) e
  have hp : MeasurePreserving p (jointHybridLaw (b ∘ e)) (jointHybridLaw b) :=
    measurePreserving_piCongrLeft (fun i => jointHybridBlockMeasure (b i)) e
  unfold hybridCharacteristic
  calc
    _ = ∫ x, smoothPhase t (∑ j, β j * jointHybridPolynomial b (role j) (c j) (p x))
        ∂jointHybridLaw (b ∘ e) := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [jointHybridPolynomial_phasePerm b e]
      rfl
    _ = _ := hp.integral_comp' (fun y => smoothPhase t (∑ j, β j * jointHybridPolynomial b (role j) (c j) y))

#print axioms hybridCharacteristic_reindex
end Green17.PhaseHaar
