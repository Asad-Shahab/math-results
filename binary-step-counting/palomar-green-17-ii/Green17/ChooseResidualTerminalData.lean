module
public import Green17.JointHybridTerminalRead
public import Green17.CommonPhysicalTailCoefficient

public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct Green17.PrefixHitting

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ)
variable (hU : (U : Filter ℕ) ≤ atTop)
variable (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ) (d : ℕ → ℕ)

set_option maxHeartbeats 1600000 in
/-- Assemble one actual Gaussian catalogue and one common residual-tail
coefficient family for every physical witness and every role. -/
theorem exists_residualTerminalData
    (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0)
    (R : ℕ → ℝ) (hR0 : ∀ r, 0 ≤ R r)
    (hR : ∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2) :
    ∃ (F : ∀ m, ℕ → PrimitiveFiniteForm U (LocalComplementSpace N m))
      (ν ξ : ProbabilityMeasure (ℕ → ℝ))
      (Z : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ))
      (C : ℕ → ∀ m, RawCoefficientFamily m (ℕ → ℝ)),
      let γ := (ξ : Measure (ℕ → ℝ)).map (residualRoleRead 0)
      let b m := fun a => physicalPadForm N U m (F m a)
      let D m := catalogueDegrees U (FullRoleSpace N) (b m)
      let A m := catalogueFamilies U (FullRoleSpace N) (b m)
      TernaryMixedRoleMarginals (fun i => Fin (N i)) U
        (physicalResidualDegree (J := ℕ) (complementResidualDegree D))
        (physicalResidualCatalogue (fun i => Fin (N i)) U hU (globalPhysicalSite N hN)
          (complementResidualDegree D) (complementResidualFamily N D A)) ξ ∧
      MeasurePreserving (coordinateRelabel complementResidualRename) (ξ : Measure (ℕ → ℝ)) (ν : Measure (ℕ → ℝ)) ∧
      (∀ j, MeasurePreserving (residualRoleProductRead j) (ξ : Measure (ℕ → ℝ)) (roleRawProd γ true)) ∧
      (∀ r m h, Measurable (C r m h)) ∧
      (∀ r m h j,
        ((Z (coherentCoeffCode r h j)) : (ℕ → ℝ) → ℝ) ∘ coordinateRelabel complementResidualRename
          =ᵐ[(ξ : Measure (ℕ → ℝ))] C r m h ∘ residualLaterPairRead m j) ∧
      (∀ r m h, MemLp (C r m h) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m))) ∧
      (∀ r, Measurable (allGaussianResidualFeature (C r)) ∧
        MemLp (allGaussianResidualFeature (C r)) 2 (roleRawProd γ true) ∧
        ∀ m, allGaussianResidualFeature (C r) =ᵐ[roleRawProd γ true]
          hybridRawPolynomial true m (C r m) ∘ hybridRawRead m) ∧
      ∀ (s : Finset ℕ) (β : ℕ → ℝ) (t : ℝ),
        Tendsto (fun i => ∫ x, smoothPhase t ((∑ r ∈ s, β r • prefixCoherencePhysical N hN c d r i) x)
          ∂std (FullAtomSpace N i)) (U : Filter ℕ)
          (𝓝 (∫ x, smoothPhase t ((∑ r ∈ s, β r • Z r) x) ∂(ν : Measure (ℕ → ℝ)))) := by
  classical
  obtain ⟨F,ν,Z,hν,hSupp,hRaw,hCo,hCommon,hW⟩ :=
    exists_globalGaussianPrefix_sharedCoherence N hN c d U hU hGrow hd R hR0 hR
  let b (m : ℕ) := fun a => physicalPadForm N U m (F m a)
  let D (m : ℕ) := catalogueDegrees U (FullRoleSpace N) (b m)
  let A (m : ℕ) := catalogueFamilies U (FullRoleSpace N) (b m)
  have hD (m k : ℕ) : 0 < D m k := catalogueDegrees_pos _ _ _ _
  have hA (m k : ℕ) : gradeClass _ U _ (A m k) ∈ rolePrimitiveSpace (fun i => Fin (N i)) U (D m k) :=
    catalogueFamilies_primitive _ _ _ _
  obtain ⟨ξ,hξ,hI,hmap⟩ := exists_complementResidual_extension N hN U hU D A ν hν hD hA
  have mp : MeasurePreserving (coordinateRelabel complementResidualRename)
      (ξ : Measure (ℕ → ℝ)) (ν : Measure (ℕ → ℝ)) :=
    ⟨measurable_coordinateRelabel _,congrArg ProbabilityMeasure.toMeasure hmap⟩
  let γ := (ξ : Measure (ℕ → ℝ)).map (residualRoleRead 0)
  letI : IsProbabilityMeasure γ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_coordinateRelabel _).aemeasurable).mpr inferInstance
  have hLaw (j : Fin 3) : MeasurePreserving (residualRoleProductRead j) (ξ : Measure (ℕ → ℝ))
      (roleRawProd γ true) := residualRoleProductRead_preserving N hN U hU D A ξ hξ hI hGrow hD j
  have hc (r m : ℕ) (h : Fin m → Fin 3) : ∃ f, Measurable f ∧ ∀ j,
      ((Z (coherentCoeffCode r h j)) : (ℕ → ℝ) → ℝ) ∘ coordinateRelabel complementResidualRename
        =ᵐ[(ξ : Measure (ℕ → ℝ))] f ∘ residualLaterPairRead m j := by
    let W (j : Fin 3) := Z (coherentCoeffCode r h j)
    have hSupp' : W 0 ∈ Set.range (wickRestrictLp (complementRoleCoordinates m 0) (ν : Measure (ℕ → ℝ))) := by
      have hs := hSupp (coherentCoeffCode r h 0)
      have he : globalJointTestDecode (coherentCoeffCode r h 0) =
          .inl (m,physicalPrefixCoeffIndex r h,0) := globalJointTestDecode_encode _
      rw [he] at hs
      exact hs
    obtain ⟨f,hf,hF⟩ := hCommon m (physicalPrefixCoeffIndex r h)
    exact exists_commonPhysical_tailCoefficient N hN U hU D A hGrow ξ hξ ν mp m
      (fun k => Eventually.of_forall (fun i => globalComplementForms_supported N U F m k i))
      W hSupp' f hf hF
  choose C hC hCp using hc
  have hG (r : ℕ) := residualFeature_coherent ξ ν γ mp hLaw Z r (C r) (hC r) (hCp r) hRaw
    (fun m j => hCo m r j)
  exact ⟨F,ν,ξ,Z,C,hξ,mp,hLaw,hC,hCp,fun r => (hG r).1,fun r => (hG r).2,hW⟩

#print axioms exists_residualTerminalData
end Green17.PhaseHaar
