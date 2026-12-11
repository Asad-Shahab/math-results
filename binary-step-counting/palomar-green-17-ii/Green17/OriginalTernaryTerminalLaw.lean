module
public import Green17.ActualHybridCharacteristicBridge
public import Green17.ChooseResidualTerminalData
public import Green17.OriginalTernaryCharacteristic

public section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct Green17.PrefixHitting

set_option maxHeartbeats 1800000 in
/-- Every finite characteristic test of the original ternary polynomials
converges to features of one actual all-ternary raw and Gaussian residual
model. All three roles apply the same feature functions. -/
theorem exists_originalTernary_terminalLaw
    (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ) (d : ℕ → ℕ)
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0)
    (R : ℕ → ℝ) (hR0 : ∀ r, 0 ≤ R r)
    (hR : ∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2) :
    ∃ (F : ∀ m, ℕ → PrimitiveFiniteForm U (LocalComplementSpace N m))
      (ξ : ProbabilityMeasure (ℕ → ℝ))
      (Z : ℕ → ResidualWord false → ℝ),
      let γ := (ξ : Measure (ℕ → ℝ)).map (residualRoleRead 0)
      let b m := fun a => physicalPadForm N U m (F m a)
      let D m := catalogueDegrees U (FullRoleSpace N) (b m)
      let A m := catalogueFamilies U (FullRoleSpace N) (b m)
      TernaryMixedRoleMarginals (fun i => Fin (N i)) U
        (physicalResidualDegree (J := ℕ) (complementResidualDegree D))
        (physicalResidualCatalogue (fun i => Fin (N i)) U hU (globalPhysicalSite N hN)
          (complementResidualDegree D) (complementResidualFamily N D A)) ξ ∧
      (∀ r, Measurable (Z r)) ∧
      ∀ (s : Finset (ℕ × Fin 3)) (β : s → ℝ) (t : ℝ),
        Tendsto (fun i => hybridCharacteristic (fun _ : Fin (N i) => false)
          (fun j : s => c j.val.1 i) (fun j => j.val.2) β t) (U : Filter ℕ)
        (𝓝 (∫ x : JointRawResidualSpace, smoothPhase t
          (∑ j : s, β j * Z j.val.1 (fullTernaryTerminalRead j.val.2 x))
            ∂((ξ : Measure (ℕ → ℝ)).prod rawJointWordLaw))) := by
  classical
  obtain ⟨e,hed,heR,heT⟩ := exists_orderedFeatures N c d R hd hR
  let g := orderedFeature N c e
  obtain ⟨F,ν,ξ,Q,C,hξ,hmap,hLaw,hC,hCoeff,hCL,hF,hW⟩ :=
    exists_residualTerminalData N hN U hU g d hGrow hed R hR0 heR
  let γ := (ξ : Measure (ℕ → ℝ)).map (residualRoleRead 0)
  letI : IsProbabilityMeasure γ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_coordinateRelabel _).aemeasurable).mpr inferInstance
  let ζ := (ξ : Measure (ℕ → ℝ)).prod rawJointWordLaw
  have hg (r : ℕ) := exists_jointTernaryTerminal_L2 (ξ : Measure (ℕ → ℝ)) γ hLaw
    (C r) (hC r) (hCL r) (allGaussianResidualFeature (C r)) (hF r).1 (hF r).2.1 (hF r).2.2
  choose P hP using hg
  let V (r : ℕ) (j : Fin 3) (m : ℕ) :=
    jointHybridRealization (ξ : Measure (ℕ → ℝ)) γ j (hLaw j) m (C r m) (hCL r m)
  let W (r : ℕ) (j : Fin 3) := jointTerminalPull (ξ : Measure (ℕ → ℝ)) γ j (hLaw j) (P r)
  have hPae (r : ℕ) := (Lp.memLp (P r)).aestronglyMeasurable.aemeasurable
  let Z (r : ℕ) := (hPae r).mk (P r)
  refine ⟨F,ξ,Z,hξ,fun r => (hPae r).measurable_mk,?_⟩
  intro s β t
  let εW (r : ℕ) := (influenceWeight (featureInfluenceBudget d R) r)⁻¹
  have hB (r : ℕ) : 0 ≤ featureInfluenceBudget d R r := by unfold featureInfluenceBudget; positivity
  obtain ⟨ε,hε,hERR⟩ := physicalPrefix_error N g d R εW U hU hed heR
    (fun r => (inv_pos.mpr (influenceWeight_pos _ hB r)).le) heT s β t
  let hY := fun m i => hybridCharacteristic (physicalPrefixMask N m)
    (fun j : s => g j.val.1 i) (fun j => j.val.2) β t
  let lim (m : ℕ) := ∫ x, smoothPhase t ((∑ j : s, β j • V j.val.1 j.val.2 m) x) ∂ζ
  let f (m : ℕ) := ∫ x, smoothPhase t ((∑ j : s, β j • W j.val.1 j.val.2) x) ∂ζ
  have hlim : Tendsto lim atTop (𝓝 (f 0)) :=
    lp_finite_smoothPhase_tendsto ζ atTop Finset.univ _ _
      (fun j _ => hP j.val.1 j.val.2) β t
  have hCut (m : ℕ) : Tendsto (hY m) (U : Filter ℕ) (𝓝 (lim m)) := by
    have h := coherentTernaryPrefixWeak N hN g d U hGrow hed R hR0 heR ν Q hW m s β t
    have heq := actualHybridCharacteristic_eq ξ ν γ hmap hLaw Q m s β t (fun r => C r m)
      (fun r => hCL r m) (fun r => hCoeff r m)
    dsimp only at h heq
    rw [← heq] at h
    exact h
  have hMain := tendsto_of_eventually_approx_cutoffs (U : Filter ℕ) _ hY lim (f 0) ε hε hlim hCut hERR
  have hOrig := hMain.congr' (Eventually.of_forall (fun i =>
    hybridCharacteristic_reindex (fun _ : Fin (N i) => false) (e i)
      (fun j : s => c j.val.1 i) (fun j => j.val.2) β t))
  have hFinal : f 0 = (∫ x : JointRawResidualSpace, smoothPhase t
      (∑ j : s, β j * Z j.val.1 (fullTernaryTerminalRead j.val.2 x)) ∂ζ) := by
    apply integral_congr_ae
    have H := (Lp.coeFn_finsetSum Finset.univ (fun j : s => β j • W j.val.1 j.val.2)).trans
      (eventuallyEq_sum (fun j _ => Lp.coeFn_smul (β j) (W j.val.1 j.val.2)))
    have hWae : ∀ᵐ x ∂ζ, ∀ j : s,
        W j.val.1 j.val.2 x = Z j.val.1 (fullTernaryTerminalRead j.val.2 x) := by
      apply ae_all_iff.2
      intro j
      let p := fullTernaryTerminalRead_preserving (ξ : Measure (ℕ → ℝ)) γ j.val.2 (hLaw j.val.2)
      exact (Lp.coeFn_compMeasurePreserving (P j.val.1) p).trans
        (p.quasiMeasurePreserving.ae_eq_comp (hPae j.val.1).ae_eq_mk)
    filter_upwards [H,hWae] with x hx hw
    rw [hx]
    congr 1
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hw]
  rwa [← hFinal]

#print axioms exists_originalTernary_terminalLaw
end Green17.PhaseHaar
