module
public import Green17.PhysicalPrefixError
public import Green17.HybridCharacteristicReindex
public import Green17.HybridCauchyDiagonal

public section
open MeasureTheory Filter
open scoped Topology BigOperators BoundedContinuousFunction
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

set_option maxHeartbeats 1000000 in
/-- Every finite original ternary characteristic test converges along the
same ultrafilter, and that limit is the increasing-cutoff limit of the
fixed-prefix tests on one exact Gaussian coefficient law. -/
theorem exists_originalTernary_characteristic
    (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ) (d : ℕ → ℕ)
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0)
    (R : ℕ → ℝ) (hR0 : ∀ r, 0 ≤ R r)
    (hR : ∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2) :
    ∃ (e : ∀ i, Equiv.Perm (Fin (N i)))
      (F : ∀ m, ℕ → PrimitiveFiniteForm U (LocalComplementSpace N m))
      (ν : ProbabilityMeasure (ℕ → ℝ))
      (Z : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)),
      let p (m : ℕ) := fun a => physicalPadForm N U m (F m a)
      GlobalPhysicalMarginals N hN U (fun _ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (p m))
        (fun m => catalogueFamilies U (FullRoleSpace N) (p m)) ν ∧
      (∀ r, Z r ∈ Set.range (wickRestrictLp (complementRoleCoordinates (physicalPrefixPhaseIndex r).1
        (physicalPrefixPhaseIndex r).2.2) (ν : Measure (ℕ → ℝ)))) ∧
      ∀ (s : Finset (ℕ × Fin 3)) (β : s → ℝ) (t : ℝ),
        let role (j : s) := j.val.2
        let lim (m : ℕ) :=
          let idx : (s × (Fin m → Fin 3)) ↪ ℕ := physicalPrefixSelect (Function.Embedding.subtype (· ∈ s))
          let μ := Measure.pi (fun _ : Fin m => (ternaryPhaseProbability : Measure ternaryPhaseSupport))
          ∫ a, ∫ x, physicalPrefixWeakTest role β t a
            (lpVectorRead (ν : Measure (ℕ → ℝ)) (fun j => Z (idx j)) x)
            ∂(ν : Measure (ℕ → ℝ)) ∂μ
        ∃ L, Tendsto lim atTop (𝓝 L) ∧
          Tendsto (fun i => hybridCharacteristic (fun _ : Fin (N i) => false)
            (fun j : s => c j.val.1 i) role β t) (U : Filter ℕ) (𝓝 L) := by
  classical
  obtain ⟨e,hed,heR,heTail⟩ := exists_orderedFeatures N c d R hd hR
  let f := orderedFeature N c e
  obtain ⟨F,ν,Z,hν,hSupp,hW⟩ := exists_jointHybridPrefix_globalWeak N hN U hU hGrow f d hed R hR0 heR
  refine ⟨e,F,ν,Z,hν,hSupp,?_⟩
  intro s β t
  let W r := (influenceWeight (featureInfluenceBudget d R) r)⁻¹
  have h0 (r : ℕ) : 0 ≤ featureInfluenceBudget d R r := by unfold featureInfluenceBudget; positivity
  have hw (r : ℕ) : 0 ≤ W r := (inv_pos.mpr (influenceWeight_pos _ h0 r)).le
  obtain ⟨ε,hε,hErr⟩ := physicalPrefix_error N f d R W U hU hed heR hw heTail s β t
  obtain ⟨L,hLm,hLo⟩ := exists_tendsto_of_approx_cutoffs (U : Filter ℕ)
    (fun i => hybridCharacteristic (fun _ : Fin (N i) => false) (fun j : s => f j.val.1 i)
      (fun j => j.val.2) β t)
    (fun m i => hybridCharacteristic (physicalPrefixMask N m) (fun j : s => f j.val.1 i)
      (fun j => j.val.2) β t) _ ε hε (fun m => hW m s β t) hErr
  refine ⟨L,hLm,hLo.congr' (Eventually.of_forall fun i => ?_)⟩
  exact hybridCharacteristic_reindex (fun _ : Fin (N i) => false) (e i)
    (fun j : s => c j.val.1 i) (fun j => j.val.2) β t

#print axioms exists_originalTernary_characteristic
end Green17.PhaseHaar
