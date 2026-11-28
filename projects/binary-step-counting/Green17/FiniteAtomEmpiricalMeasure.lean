module
public import Green17.CountablePhaseObservationLaw
public import Green17.CharacteristicJointEmpirical
public import Green17.TernaryPhaseSupportLaw

public section
open MeasureTheory Set
open scoped Topology ENNReal BigOperators
namespace Green17.PhaseHaar
open Green17.CharacteristicRefinement Green17

theorem finiteEmpirical_apply_eq_measure_map {X Y : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (g : X → Y)
    (hμ : ∑ x, (μ : Measure X).real {x} = 1) :
    (empiricalProbability (fun x => (μ : Measure X).real {x})
      (fun _ => measureReal_nonneg) hμ g : Measure Y) = (μ : Measure X).map g := by
  classical
  apply Measure.ext
  intro s hs
  rw [empiricalProbability_apply _ _ _ _ hs,Measure.map_apply (measurable_of_finite g) hs]
  have h : ((μ : Measure X) (g ⁻¹' s)).toReal =
      ∑ x, if g x ∈ s then (μ : Measure X).real {x} else 0 := by
    classical
    let A := Finset.univ.filter (fun x : X => g x ∈ s)
    have hA : (A : Set X) = g ⁻¹' s := by ext x; simp [A]
    rw [← hA,← Measure.real,← sum_measureReal_singleton,Finset.sum_filter]
  rw [← h, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The concrete, finite-atom empirical representation and the product
measure representation used in the phase tests are the same law. -/
theorem finiteWordEmpirical_apply_eq_measure_map {D Y : Type*} [Fintype D]
    [MeasurableSpace D] [MeasurableSingletonClass D] [MeasurableSpace Y]
    (μ : Measure D) [IsProbabilityMeasure μ] (n : ℕ) (g : (Fin n → D) → Y) :
    (empiricalProbability (coordinateProductWeight (fun _ d => μ.real {d}))
      (fun _ => Finset.prod_nonneg fun _ _ => measureReal_nonneg) (finitePi_weight_total μ) g : Measure Y) =
      (Measure.pi fun _ : Fin n => μ).map g := by
  let ρ : ProbabilityMeasure (Fin n → D) := ⟨Measure.pi (fun _ => μ),inferInstance⟩
  have h (x : Fin n → D) : (ρ : Measure (Fin n → D)).real {x} =
      coordinateProductWeight (fun _ d => μ.real {d}) x := by
    change ((Measure.pi (fun _ : Fin n => μ)) {x}).toReal = _
    rw [Measure.pi_singleton,ENNReal.toReal_prod]
    rfl
  have hρ : (∑ x, (ρ : Measure (Fin n → D)).real {x}) = 1 := by
    simp_rw [h]
    exact finitePi_weight_total μ
  have he := finiteEmpirical_apply_eq_measure_map ρ g hρ
  rw [← show (ρ : Measure (Fin n → D)).map g = (Measure.pi fun _ : Fin n => μ).map g from rfl,
    ← he]
  apply Measure.ext
  intro s hs
  have L := empiricalProbability_apply (coordinateProductWeight (fun (_ : Fin n) d => μ.real {d}))
    (fun _ => Finset.prod_nonneg fun _ _ => measureReal_nonneg) (finitePi_weight_total μ) g hs
  have R := empiricalProbability_apply (fun x => (ρ : Measure (Fin n → D)).real {x})
    (fun _ => measureReal_nonneg) hρ g hs
  exact L.trans ((by simp_rw [h] : _ = _).trans R.symm)

#print axioms finiteWordEmpirical_apply_eq_measure_map
end Green17.PhaseHaar
