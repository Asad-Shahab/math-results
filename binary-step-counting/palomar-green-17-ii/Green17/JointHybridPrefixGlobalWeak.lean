module
public import Green17.PhysicalPrefixGlobalWeak
public import Green17.PhysicalPrefixExpectation

public section
open MeasureTheory Filter
open scoped Topology BigOperators BoundedContinuousFunction
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

set_option maxHeartbeats 1000000 in
/-- One Gaussian model supplies weak limits for all fixed physical cutoff
sizes and for all finite sets of role-feature tests of the real ternary prefix. -/
theorem exists_jointHybridPrefix_globalWeak
    (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ) (d : ℕ → ℕ)
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0)
    (R : ℕ → ℝ) (hR0 : ∀ r, 0 ≤ R r)
    (hR : ∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2) :
    ∃ (F : ∀ m, ℕ → PrimitiveFiniteForm U (LocalComplementSpace N m))
      (ν : ProbabilityMeasure (ℕ → ℝ))
      (Z : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)),
      let p (m : ℕ) := fun a => physicalPadForm N U m (F m a)
      GlobalPhysicalMarginals N hN U (fun _ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (p m))
        (fun m => catalogueFamilies U (FullRoleSpace N) (p m)) ν ∧
      (∀ r, Z r ∈ Set.range (wickRestrictLp (complementRoleCoordinates (physicalPrefixPhaseIndex r).1
        (physicalPrefixPhaseIndex r).2.2) (ν : Measure (ℕ → ℝ)))) ∧
      ∀ (m : ℕ) (s : Finset (ℕ × Fin 3)) (β : s → ℝ) (t : ℝ),
        let e : (s × (Fin m → Fin 3)) ↪ ℕ := physicalPrefixSelect (Function.Embedding.subtype (· ∈ s))
        let μ := Measure.pi (fun _ : Fin m => (ternaryPhaseProbability : Measure ternaryPhaseSupport))
        let role (j : s) := j.val.2
        Tendsto (fun i => ∫ x, smoothPhase t
          (∑ j : s, β j * jointHybridPolynomial (physicalPrefixMask N m)
            (role j) (c j.val.1 i) x)
          ∂jointHybridLaw (physicalPrefixMask N m)) (U : Filter ℕ)
          (𝓝 (∫ a, ∫ x, physicalPrefixWeakTest role β t a
            (lpVectorRead (ν : Measure (ℕ → ℝ)) (fun j => Z (e j)) x)
            ∂(ν : Measure (ℕ → ℝ)) ∂μ)) := by
  classical
  obtain ⟨F,ν,Z,hν,hSupp,hW⟩ := exists_physicalPrefix_globalWeak N hN U hU hGrow c d hd R hR0 hR
  refine ⟨F,ν,Z,hν,hSupp,?_⟩
  intro m s β t
  apply (hW m s β t).congr'
  filter_upwards [(tendsto_atTop.1 hGrow) m] with i hi
  exact (physicalPrefixExpectation_eq N hi (fun j : s => c j.val.1 i)
    (fun j : s => j.val.2) β t).symm

#print axioms exists_jointHybridPrefix_globalWeak
end Green17.PhaseHaar
