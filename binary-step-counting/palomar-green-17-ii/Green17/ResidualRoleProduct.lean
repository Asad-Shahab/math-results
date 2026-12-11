module
public import Green17.PhysicalResidualCoefficientSupport
public import Green17.GlobalPhysicalProduct

public section
open MeasureTheory ProbabilityTheory Filter WithLp Matrix
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

@[expose] noncomputable def residualRawBlock (r : ℕ) (x : ℕ → ℝ) :
    EuclideanSpace ℝ (Fin 2 × Fin 3) :=
  toLp 2 (fun p => physicalResidualRawRead (J := ℕ) (K := ComplementResidualIndex) x ((r,p.1),p.2))

theorem measurable_residualRawBlock (r : ℕ) : Measurable (residualRawBlock r) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun _ => measurable_pi_apply _)

@[expose] def rawBlockRolePair (j : Fin 3) (z : EuclideanSpace ℝ (Fin 2 × Fin 3)) : ℝ × ℝ :=
  (z (0,j),z (1,j))

theorem rawBlockRolePair_preserving (j : Fin 3) :
    MeasurePreserving (rawBlockRolePair j) gaussianRawObservationLaw gaussianPairMeasure := by
  have hM : Measurable (rawBlockRolePair j) := by unfold rawBlockRolePair; fun_prop
  refine ⟨hM,?_⟩
  unfold gaussianRawObservationLaw
  rw [Measure.map_map hM (matrixEuclideanMap rawGaussianObservationMatrix).continuous.measurable]
  exact ternaryGaussian_role_pair_marginal j

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ)
variable (hU : (U : Filter ℕ) ≤ atTop)
variable (d : ℕ → ℕ → ℕ) (A : ∀ m k, GradeFamilies (FullRoleSpace N) (d m k))
local notation "S" => (fun i => Fin (N i))
local notation "D" => (physicalResidualDegree (J := ℕ) (complementResidualDegree d))
local notation "B" => (physicalResidualCatalogue S U hU (globalPhysicalSite N hN)
  (complementResidualDegree d) (complementResidualFamily N d A))

set_option maxHeartbeats 800000 in
theorem residualRawBlock_allLaw
    (ξ : ProbabilityMeasure (ℕ → ℝ)) (hξ : TernaryMixedRoleMarginals S U D B ξ)
    (hGrow : Tendsto N (U : Filter ℕ) atTop) (hD : ∀ m k, 0 < d m k) :
    (ξ : Measure (ℕ → ℝ)).map (fun x r => residualRawBlock r x) =
      Measure.infinitePi (fun _ : ℕ => gaussianRawObservationLaw) := by
  let ν := ξ.map (coordinateRelabel complementResidualRename)
  have hν := complementResidual_oldMarginals N hN U hU d A ξ hξ
  have h := globalPhysical_allRawLaw N hN U (fun _ => ℕ) d A ν hν hGrow hD
  let r (x : ℕ → ℝ) (k : ℕ) := globalRawRead (fun _ => ℕ) k x
  have hr : Measurable r := Measurable.of_eval (fun k => measurable_globalRawRead _ k)
  change ((ξ : Measure (ℕ → ℝ)).map (coordinateRelabel complementResidualRename)).map r = _ at h
  rw [Measure.map_map hr (measurable_coordinateRelabel _)] at h
  convert h using 2
  funext x k
  unfold r globalRawRead residualRawBlock physicalResidualRawRead coordinateRelabel
  simp only [Function.comp_apply]
  congr 1
  funext p
  rw [complementResidualRename_role]
  rfl

@[expose] noncomputable def residualRolePairRead (j : Fin 3) (x : ℕ → ℝ) (r : ℕ) : ℝ × ℝ :=
  rawBlockRolePair j (residualRawBlock r x)

theorem residualRolePairRead_allLaw
    (ξ : ProbabilityMeasure (ℕ → ℝ)) (hξ : TernaryMixedRoleMarginals S U D B ξ)
    (hGrow : Tendsto N (U : Filter ℕ) atTop) (hD : ∀ m k, 0 < d m k) (j : Fin 3) :
    (ξ : Measure (ℕ → ℝ)).map (residualRolePairRead j) =
      Measure.infinitePi (fun _ : ℕ => gaussianPairMeasure) := by
  let f (z : ℕ → EuclideanSpace ℝ (Fin 2 × Fin 3)) (r : ℕ) := rawBlockRolePair j (z r)
  have hf : Measurable f := Measurable.of_eval fun r =>
    (rawBlockRolePair_preserving j).measurable.comp (measurable_pi_apply r)
  have hr : Measurable (fun x r => residualRawBlock r x) :=
    Measurable.of_eval fun r => measurable_residualRawBlock r
  change (ξ : Measure (ℕ → ℝ)).map (f ∘ fun x r => residualRawBlock r x) = _
  rw [← Measure.map_map hf hr,residualRawBlock_allLaw N hN U hU d A ξ hξ hGrow hD]
  letI : IsProbabilityMeasure gaussianRawObservationLaw := by
    unfold gaussianRawObservationLaw
    exact (Measure.isProbabilityMeasure_map_iff
      (matrixEuclideanMap rawGaussianObservationMatrix).continuous.aemeasurable).mpr inferInstance
  rw [Measure.infinitePi_map_pi _ (fun _ => (rawBlockRolePair_preserving j).measurable)]
  simp only [(rawBlockRolePair_preserving j).map_eq]

@[expose] def residualKeyAt (n : ℕ) : ComplementResidualIndex :=
  (Encodable.decode (α := ComplementResidualIndex) n).getD (.inr ())

@[expose] def residualRoleRead (j : Fin 3) : (ℕ → ℝ) → ℕ → ℝ :=
  coordinateRelabel (fun n => ternaryMixedRoleLabel (Sum.inr (Sum.inr (residualKeyAt n)) : GlobalResidualLabel) j)

theorem residualRoleRead_commonLaw
    (ξ : ProbabilityMeasure (ℕ → ℝ)) (hξ : TernaryMixedRoleMarginals S U D B ξ) (j : Fin 3) :
    (ξ : Measure (ℕ → ℝ)).map (residualRoleRead j) =
      (ξ : Measure (ℕ → ℝ)).map (residualRoleRead 0) :=
  congrArg ProbabilityMeasure.toMeasure
    (ternaryMixedRole_sameMarginal S U hU D B ξ hξ (fun n => .inr (.inr (residualKeyAt n))) j 0)

@[expose] noncomputable def residualRoleProductRead (j : Fin 3) (x : ℕ → ℝ) :
    (ℕ → ℝ) × (ℕ → ℝ × ℝ) :=
  (residualRoleRead j x,residualRolePairRead j x)

theorem residualRoleProductRead_preserving
    (ξ : ProbabilityMeasure (ℕ → ℝ)) (hξ : TernaryMixedRoleMarginals S U D B ξ)
    (hI : IndepFun (physicalResidualRawRead (J := ℕ) (K := ComplementResidualIndex))
      (physicalResidualTailRead (J := ℕ) (K := ComplementResidualIndex)) (ξ : Measure (ℕ → ℝ)))
    (hGrow : Tendsto N (U : Filter ℕ) atTop) (hD : ∀ m k, 0 < d m k) (j : Fin 3) :
    MeasurePreserving (residualRoleProductRead j) (ξ : Measure (ℕ → ℝ))
      (((ξ : Measure (ℕ → ℝ)).map (residualRoleRead 0)).prod
        (Measure.infinitePi fun _ : ℕ => gaussianPairMeasure)) := by
  let p (x : ((ℕ × Fin 2) × Fin 3) → ℝ) (r : ℕ) := (x ((r,0),j),x ((r,1),j))
  let q (x : (ComplementResidualIndex × Fin 3) → ℝ) (n : ℕ) := x (residualKeyAt n,j)
  have hp : Measurable p := Measurable.of_eval fun _ =>
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hq : Measurable q := Measurable.of_eval fun _ => measurable_pi_apply _
  have hRaw : Measurable (physicalResidualRawRead (J := ℕ) (K := ComplementResidualIndex)) :=
    Measurable.of_eval (fun q => measurable_pi_apply _)
  have hP : Measurable (residualRolePairRead j) :=
    hp.comp hRaw
  have hQ : Measurable (residualRoleRead j) := measurable_coordinateRelabel _
  have H : IndepFun (residualRoleRead j) (residualRolePairRead j) (ξ : Measure (ℕ → ℝ)) :=
    (hI.comp hp hq).symm
  refine ⟨hQ.prodMk hP,?_⟩
  unfold residualRoleProductRead
  rw [H.map_prod_eq_prod_map_map hQ.aemeasurable hP.aemeasurable,
    residualRoleRead_commonLaw N hN U hU d A ξ hξ,
    residualRolePairRead_allLaw N hN U hU d A ξ hξ hGrow hD]

#print axioms residualRoleProductRead_preserving
#print axioms residualRolePairRead_allLaw
end Green17.PhaseHaar
