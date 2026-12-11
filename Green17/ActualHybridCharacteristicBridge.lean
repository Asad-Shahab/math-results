module
public import Green17.JointTernaryTerminalConvergence
public import Green17.CoherentTernaryPrefixWeak

public section
open Filter MeasureTheory
open scoped BigOperators Topology
namespace Green17.PhaseHaar
open Green17.PrefixHitting Green17.SymmetricChaos HermiteProduct

variable (ξ ν : ProbabilityMeasure (ℕ → ℝ)) (γ : Measure (ℕ → ℝ)) [IsProbabilityMeasure γ]
variable (mp : MeasurePreserving (coordinateRelabel complementResidualRename)
  (ξ : Measure (ℕ → ℝ)) (ν : Measure (ℕ → ℝ)))
variable (H : ∀ j, MeasurePreserving (residualRoleProductRead j) (ξ : Measure (ℕ → ℝ)) (roleRawProd γ true))
variable (Z : ℕ → (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)

theorem globalComplementPrefixSelect_coherent {m : ℕ} (s : Finset (ℕ × Fin 3))
    (j : s) (h : Fin m → Fin 3) :
    globalComplementOnlyCode (physicalPrefixSelect (Function.Embedding.subtype (· ∈ s)) (j,h)) =
      coherentCoeffCode j.val.1 h j.val.2 := rfl

include mp in
set_option maxHeartbeats 1500000 in
/-- The actual mixed terminal characteristic test is the fixed-cutoff test
already identified from the finite physical experiments. -/
theorem actualHybridCharacteristic_eq (m : ℕ) (s : Finset (ℕ × Fin 3))
    (β : s → ℝ) (t : ℝ) (c : ℕ → RawCoefficientFamily m (ℕ → ℝ))
    (hc : ∀ r h, MemLp (c r h) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m)))
    (hCoeff : ∀ r h j, ((Z (coherentCoeffCode r h j)) : (ℕ → ℝ) → ℝ) ∘
       coordinateRelabel complementResidualRename =ᵐ[(ξ : Measure (ℕ → ℝ))] c r h ∘ residualLaterPairRead m j) :
    let e : (s × (Fin m → Fin 3)) ↪ ℕ := physicalPrefixSelect (Function.Embedding.subtype (· ∈ s))
    let μ := Measure.pi (fun _ : Fin m => (ternaryPhaseProbability : Measure ternaryPhaseSupport))
    (∫ x, smoothPhase t ((∑ j : s, β j • jointHybridRealization
      (ξ : Measure (ℕ → ℝ)) γ j.val.2 (H j.val.2) m (c j.val.1) (hc j.val.1)) x)
      ∂((ξ : Measure (ℕ → ℝ)).prod rawJointWordLaw)) =
    (∫ a, ∫ x, physicalPrefixWeakTest (fun j : s => j.val.2) β t a
      (lpVectorRead (ν : Measure (ℕ → ℝ)) (fun j => Z (globalComplementOnlyCode (e j))) x)
        ∂(ν : Measure (ℕ → ℝ)) ∂μ) := by
  classical
  let ζ := (ξ : Measure (ℕ → ℝ)).prod rawJointWordLaw
  let μ := Measure.pi (fun _ : Fin m => (ternaryPhaseProbability : Measure ternaryPhaseSupport))
  let e : (s × (Fin m → Fin 3)) ↪ ℕ := physicalPrefixSelect (Function.Embedding.subtype (· ∈ s))
  let V (j : s) := jointHybridRealization (ξ : Measure (ℕ → ℝ)) γ j.val.2 (H j.val.2) m
    (c j.val.1) (hc j.val.1)
  let φ (a : Fin m → ternaryPhaseSupport) (x : ℕ → ℝ) :=
    physicalPrefixWeakTest (fun j : s => j.val.2) β t a
      (lpVectorRead (ν : Measure (ℕ → ℝ)) (fun j => Z (globalComplementOnlyCode (e j))) x)
  let G (x : JointRawResidualSpace) : ℂ := φ (rawPrefix m x.2)
    (coordinateRelabel complementResidualRename x.1)
  have hV : ∀ᵐ x ∂ζ, ∀ j : s, V j x =
      hybridRawPolynomial false m (c j.val.1) (mixedTernaryTerminalRead m j.val.2 x) := by
    exact ae_all_iff.2 (fun j => jointHybridRealization_ae (ξ : Measure (ℕ → ℝ))
      γ j.val.2 (H j.val.2) m _ _)
  have hZ : ∀ᵐ x ∂(ξ : Measure (ℕ → ℝ)), ∀ (j : s) (h : Fin m → Fin 3),
      Z (globalComplementOnlyCode (e (j,h))) (coordinateRelabel complementResidualRename x) =
      c j.val.1 h (residualLaterPairRead m j.val.2 x) := by
    apply ae_all_iff.2
    intro j
    apply ae_all_iff.2
    intro h
    rw [show globalComplementOnlyCode (e (j,h)) = coherentCoeffCode j.val.1 h j.val.2 from
      globalComplementPrefixSelect_coherent s j h]
    exact hCoeff _ _ _
  let hfst := measurePreserving_fst (μ := (ξ : Measure (ℕ → ℝ))) (ν := rawJointWordLaw)
  have hZ' := hfst.quasiMeasurePreserving.ae hZ
  have his : (fun x => smoothPhase t ((∑ j : s, β j • V j) x)) =ᵐ[ζ] G := by
    have he := (Lp.coeFn_finsetSum Finset.univ (fun j : s => β j • V j)).trans
      (eventuallyEq_sum (fun j _ => Lp.coeFn_smul (β j) (V j)))
    filter_upwards [hV,hZ',he] with x hv hz hx
    rw [hx]
    unfold G φ physicalPrefixWeakTest lpVectorRead
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,BoundedContinuousFunction.mkOfBound_coe,
      ContinuousMap.coe_mk,WithLp.ofLp_toLp]
    change smoothPhase t (∑ j : s, β j * V j x) =
      smoothPhase t (∑ j : s, β j * ∑ h, physicalRawHeadMode (rawPrefix m x.2) j.val.2 h *
        Z (globalComplementOnlyCode (e (j,h))) (coordinateRelabel complementResidualRename x.1))
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [hv j]
    congr 1
    unfold hybridRawPolynomial
    apply Finset.sum_congr rfl
    intro h _
    rw [hz j h]
    rfl
  have hOrig : Integrable (fun x => smoothPhase t ((∑ j : s, β j • V j) x)) ζ :=
    integrable_smoothPhase_comp (Lp.aestronglyMeasurable _) t
  have hG : Integrable G ζ := hOrig.congr his
  change (∫ x, smoothPhase t ((∑ j : s, β j • V j) x) ∂ζ) = _
  rw [integral_congr_ae his,integral_prod_symm G hG]
  have hφ (a : Fin m → ternaryPhaseSupport) : AEStronglyMeasurable (φ a) (ν : Measure (ℕ → ℝ)) :=
    (physicalPrefixWeakTest _ _ _ a).continuous.measurable.comp_aemeasurable
      (aemeasurable_lpVectorRead _ _) |>.aestronglyMeasurable
  have hI (a : Fin m → ternaryPhaseSupport) :
      (∫ x, φ a (coordinateRelabel complementResidualRename x) ∂(ξ : Measure (ℕ → ℝ))) =
      ∫ x, φ a x ∂(ν : Measure (ℕ → ℝ)) := by
    rw [← integral_map mp.aemeasurable (mp.map_eq.symm ▸ hφ a),mp.map_eq]
  unfold G
  simp_rw [hI]
  have hP : MeasurePreserving (rawPrefix (B := ternaryPhaseSupport) m) rawJointWordLaw μ :=
    ⟨measurable_rawPrefix m,infiniteRawPrefix_map _ m⟩
  let L (a : Fin m → ternaryPhaseSupport) := ∫ x, φ a x ∂(ν : Measure (ℕ → ℝ))
  have hL : Measurable L := measurable_of_finite _
  change (∫ a, L (rawPrefix m a) ∂rawJointWordLaw) = ∫ a, L a ∂μ
  rw [← integral_map hP.aemeasurable hL.aestronglyMeasurable,hP.map_eq]

#print axioms actualHybridCharacteristic_eq
end Green17.PhaseHaar
