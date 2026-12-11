module
public import Green17.ProjectedCatalogueRestriction
public import Green17.TerminalCompleteHitting

public section
open Filter MeasureTheory ProbabilityTheory
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable {G B L : Type*} [AddCommGroup G] [Countable G] [AddCommGroup B]
variable (F : G →+ (L → B)) (P : Set (Fin 3 → L))

@[expose] noncomputable def originalCatalogueRole (j : Fin 3) :
    ProductTerminalJoint F P → ProductTerminalObservation (G := G) (K := K) :=
  Prod.map (Prod.map (phaseRole F P j) (fun x k => x (ternaryMixedRoleLabel k j))) (rawWordRole j)

theorem measurable_originalCatalogueRole (j : Fin 3) :
    Measurable (originalCatalogueRole F P (K := K) j) :=
  ((continuous_pullbackPhase _ _ _ _).measurable.prodMap
    (Measurable.of_eval fun _ => measurable_pi_apply _)).prodMap (measurable_rawWordRole j)

set_option maxHeartbeats 1100000 in
/-- Hitting transfers back to the actual joint catalogue law, not merely to
a law in which original observations have been replaced by approximations. -/
theorem originalCatalogue_sameSet
    (hU : (U : Filter ℕ) ≤ atTop) (hF : Function.Injective F)
    (hP : ∀ s, (fun _ => s) ∈ P)
    (hD : ∀ k, 0 < D k)
    (hA : ∀ k, gradeClass _ U (D k) (A k) ∈ rolePrimitiveSpace S U (D k))
    (z : K) (hz : D z = 1)
    (hAz : transportGradeFamilies (fun i => S i × Fin 2) hz (A z) = 0)
    (ξ : ProbabilityMeasure (ℕ → ℝ)) (hξ : TernaryMixedRoleMarginals S U D A ξ)
    (Q : Set (ProductTerminalObservation (G := G) (K := K))) (hQ : MeasurableSet Q)
    (hpos : 0 < (productTerminalJointLaw F P ξ)
      (originalCatalogueRole F P 0 ⁻¹' Q)) :
    0 < (productTerminalJointLaw F P ξ) {x | ∀ j, originalCatalogueRole F P j x ∈ Q} := by
  obtain ⟨R⟩ := exists_roleProjectionData S U hU D A (originalWindowGenerators S U D A)
    originalWindowSizes (originalWindowGenerators_primitive S U D A hA) hA
  obtain ⟨ν,hν⟩ := exists_ternaryProjectedCatalogue_model S U D A
    (originalWindowGenerators S U D A) originalWindowSizes R hD hA
  obtain ⟨C,X,hXm,hX,hγ⟩ := exists_gaussianTerminal S U D A R hU ν hν
  let q := coordinateRelabel (projectedBaseRename S U D A R z)
  have hq : MeasurePreserving q (ν : Measure (ℕ → ℝ)) (ξ : Measure (ℕ → ℝ)) :=
    ⟨measurable_coordinateRelabel _, by
      rw [← ProbabilityMeasure.toMeasure_map ν]
      rw [projectedBaseRename_map S U D A R z hz hAz ν ξ hν hξ]⟩
  let Lf : ProductTerminalJoint F P → ProductTerminalJoint F P :=
    Prod.map (Prod.map id q) id
  have hLf : MeasurePreserving Lf (productTerminalJointLaw F P ν) (productTerminalJointLaw F P ξ) :=
    ((MeasurePreserving.id _).prod hq).prod (MeasurePreserving.id _)
  let Y := productTerminalRole S U D A R F P C X
  let O := productTerminalObserve S U D A R (G := G) C hD
  let M := productTerminalMarginalLaw S U D A R (G := G) C ((ν : Measure _).map (X 0))
  have : IsProbabilityMeasure ((ν : Measure _).map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).mpr inferInstance
  have hY (j : Fin 3) : MeasurePreserving (Y j) (productTerminalJointLaw F P ν) M :=
    measurePreserving_productTerminalRole S U D A R F P C ν _ X (fun l => ⟨hXm l,hγ l 0⟩) hF hP j
  have hO : Measurable O := measurable_productTerminalObserve S U D A R C hD
  have hEq (j : Fin 3) : (O ∘ Y j) =ᵐ[productTerminalJointLaw F P ν]
      (originalCatalogueRole F P j ∘ Lf) := by
    have H : ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ k,
        gaussianTerminalOriginal S U D A R C hD (X j x) k = q x (ternaryMixedRoleLabel k j) := by
      filter_upwards [gaussianTerminalOriginal_actual S U D A R C hD hU ν hν j (X j) (hX j)] with x hx k
      simpa only [q,coordinateRelabel,projectedBaseRename_role] using hx k
    have hk : MeasurePreserving (fun x : ProductTerminalJoint F P => x.1.2)
        (productTerminalJointLaw F P ν) (ν : Measure (ℕ → ℝ)) :=
      measurePreserving_snd.comp measurePreserving_fst
    filter_upwards [hk.quasiMeasurePreserving.ae H] with x hx
    change ((phaseRole F P j x.1.1,gaussianTerminalOriginal S U D A R C hD (X j x.1.2)),
      rawWordRole j x.2) = ((phaseRole F P j x.1.1,fun k => q x.1.2 (ternaryMixedRoleLabel k j)),rawWordRole j x.2)
    rw [funext hx]
  have hm : 0 < M (O ⁻¹' Q) := by
    rw [← (hY 0).measure_preimage (hO hQ).nullMeasurableSet]
    change 0 < (productTerminalJointLaw F P ν) ((O ∘ Y 0) ⁻¹' Q)
    have hset : (O ∘ Y 0) ⁻¹' Q =ᵐ[productTerminalJointLaw F P ν]
        (Lf ⁻¹' (originalCatalogueRole F P 0 ⁻¹' Q)) :=
      (hEq 0).mono fun x e => by
        change ((O ∘ Y 0) x ∈ Q) = ((originalCatalogueRole F P 0 ∘ Lf) x ∈ Q)
        rw [e]
    rw [measure_congr hset]
    change 0 < (productTerminalJointLaw F P ν) (Lf ⁻¹' (originalCatalogueRole F P 0 ⁻¹' Q))
    rw [hLf.measure_preimage (measurable_originalCatalogueRole F P 0 hQ).nullMeasurableSet]
    exact hpos
  have hj := productTerminal_sameSet S U D A R F P C X hXm ν hν hX (fun j => hγ j 0) hU hF hP hD Q hQ hm
  have he : {x | ∀ j, O (Y j x) ∈ Q} =ᵐ[productTerminalJointLaw F P ν]
      (Lf ⁻¹' {x | ∀ j, originalCatalogueRole F P j x ∈ Q}) := by
    have H : ∀ᵐ x ∂(productTerminalJointLaw F P ν), ∀ j,
        (O ∘ Y j) x = (originalCatalogueRole F P j ∘ Lf) x := ae_all_iff.mpr hEq
    filter_upwards [H] with x hx
    simp only [Set.mem_ofPred_eq,Set.mem_preimage]
    exact propext <| forall_congr' fun j => by rw [show O (Y j x) = originalCatalogueRole F P j (Lf x) from hx j]
  rw [measure_congr he] at hj
  have hAll : MeasurableSet {x | ∀ j, originalCatalogueRole F P (K := K) j x ∈ Q} := by
    rw [show {x | ∀ j, originalCatalogueRole F P (K := K) j x ∈ Q} =
      ⋂ j, (originalCatalogueRole F P (K := K) j ⁻¹' Q) from Set.ofPred_forall _]
    exact MeasurableSet.iInter fun j => measurable_originalCatalogueRole F P j hQ
  rwa [hLf.measure_preimage hAll.nullMeasurableSet] at hj

#print axioms originalCatalogue_sameSet
end Green17.PhaseHaar
