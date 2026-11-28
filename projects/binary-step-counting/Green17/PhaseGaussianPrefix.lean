module
public import Green17.PhaseTripleLaw
public import Green17.GaussianSameSet
public import Green17.PairedPrefixHitting

/-! Same-set hitting for the exact Haar-phase law jointly with every finite
Gaussian prefix admitting a positive common diagonal contribution. -/
public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace Green17.PrefixHitting

theorem map_roles_of_common_split {K W : Type*}
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    [AddCommGroup W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    (μ : Measure K) [IsProbabilityMeasure μ] (ν : Measure W) [IsProbabilityMeasure ν]
    (law : Measure W) (D : K → W) (hD : Continuous D)
    (r : W →+ (K × K × K)) (hr : Continuous r)
    (hdiag : ∀ x, r (D x) = (x,x,x))
    (hLaw : (μ.prod ν).map (fun q => D q.1 + q.2) = law) :
    law.map r = (μ.prod (ν.map r)).map (fun q =>
      (q.2.1+q.1,q.2.2.1+q.1,q.2.2.2+q.1)) := by
  rw [← hLaw,Measure.map_map hr.measurable (by fun_prop)]
  rw [show μ.prod (ν.map r) = (μ.prod ν).map (Prod.map id r) by
    simpa only [Measure.map_id] using Measure.map_prod_map μ ν measurable_id hr.measurable]
  rw [Measure.map_map (by fun_prop) (measurable_id.prodMap hr.measurable)]
  congr 1
  funext q
  simp only [Function.comp_apply,map_add,hdiag]
  exact Prod.ext (add_comm _ _) (Prod.ext (add_comm _ _) (add_comm _ _))

open PhaseHaar GaussianPrefix

variable {G S B ι : Type*} [AddCommGroup G] [Countable G] [AddCommGroup B]
  [Fintype ι] [DecidableEq ι]

@[expose] noncomputable def allPhaseRoles (F : G →+ (S → B)) (L : Set (Fin 3 → S)) :
    phaseDual (phaseResonance F L) →+ (phaseDual (⊥ : AddSubgroup G) ×
      phaseDual (⊥ : AddSubgroup G) × phaseDual (⊥ : AddSubgroup G)) :=
  (phaseRole F L 0).prod ((phaseRole F L 1).prod (phaseRole F L 2))

omit [Countable G] in
theorem continuous_allPhaseRoles (F : G →+ (S → B)) (L : Set (Fin 3 → S)) :
    Continuous (allPhaseRoles F L) := by
  have hf (j : Fin 3) : Continuous (phaseRole F L j) := by
    unfold phaseRole
    exact continuous_pullbackPhase _ _ _ _
  change Continuous (fun x => (phaseRole F L 0 x,phaseRole F L 1 x,phaseRole F L 2 x))
  exact (hf 0).prodMk ((hf 1).prodMk (hf 2))

@[expose] def allGaussianRoles :
    EuclideanSpace ℝ (Fin 3 × ι) →+ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) where
  toFun x := (role 0 x,role 1 x,role 2 x)
  map_zero' := by simp
  map_add' x y := by
    have hr (j : Fin 3) : role j (x+y) = role j x + role j y := by ext k; rfl
    simp [hr]

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_allGaussianRoles : Continuous (allGaussianRoles (ι := ι)) :=
  (continuous_role 0).prodMk ((continuous_role 1).prodMk (continuous_role 2))

theorem phase_gaussian_sameSet
    (F : G →+ (S → B)) (hF : Function.Injective F)
    (L : Set (Fin 3 → S)) (hL : ∀ s, (fun _ => s) ∈ L)
    (c : ℝ) (hc : 0 < c) (cov : Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ)
    (hcov : (cov - commonCov c).PosSemidef)
    (W : Set (phaseDual (⊥ : AddSubgroup G) × EuclideanSpace ℝ ι)) (hW : MeasurableSet W)
    (hpos : 0 < ((phaseHaar (⊥ : AddSubgroup G)).prod (commonDraw (ι := ι) c)) W) :
    0 < (((phaseHaar (phaseResonance F L)).map (allPhaseRoles F L)).prod
      ((multivariateGaussian 0 cov).map allGaussianRoles))
        {q | (q.1.1,q.2.1) ∈ W ∧ (q.1.2.1,q.2.2.1) ∈ W ∧ (q.1.2.2,q.2.2.2) ∈ W} := by
  let γG := phaseHaar (⊥ : AddSubgroup G)
  let γE := commonDraw (ι := ι) c
  let lawG := phaseHaar (phaseResonance F L)
  let lawE := multivariateGaussian 0 cov
  let νE := multivariateGaussian 0 (cov - commonCov c)
  let rG := allPhaseRoles F L
  let rE := allGaussianRoles (ι := ι)
  let νG' := lawG.map rG
  let νE' := νE.map rE
  have : IsProbabilityMeasure γE := commonDraw_isProbability c
  have hrG : Continuous rG := continuous_allPhaseRoles F L
  have hrE : Continuous rE := continuous_allGaussianRoles
  have : IsProbabilityMeasure νG' :=
    (Measure.isProbabilityMeasure_map_iff hrG.measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure νE' :=
    (Measure.isProbabilityMeasure_map_iff hrE.measurable.aemeasurable).mpr inferInstance
  have hsG : chargesNeighborhoods νG' (0,0,0) := by
    have h := chargesNeighborhoods_map lawG rG hrG.measurable hrG 0
      (phaseHaar_charges_zero (phaseResonance F L))
    simpa only [map_zero, Prod.zero_eq_mk] using h
  have hsE : chargesNeighborhoods νE' (0,0,0) := by
    have h := chargesNeighborhoods_map νE rE hrE.measurable hrE 0
      (fun U hU hu => multivariateGaussian_zero_neighborhood_pos _ (hU.mem_nhds hu))
    simpa only [map_zero, Prod.zero_eq_mk] using h
  obtain ⟨he,he'⟩ := commonDraw_ac_volume (ι := ι) c hc
  have hgTransfer := map_roles_of_common_split γG lawG lawG (phaseDiagonal F hF L hL)
    (continuous_pullbackPhase _ _ _ _) rG hrG
    (fun x => by
      change (phaseRole F L 0 (phaseDiagonal F hF L hL x),
        phaseRole F L 1 (phaseDiagonal F hF L hL x),phaseRole F L 2 (phaseDiagonal F hF L hL x)) = _
      simp only [phaseRole_diagonal]) (map_phase_common_add F hF L hL)
  have heTransfer := map_roles_of_common_split γE νE lawE (repeatMap (J := Fin 3) (ι := ι))
    repeatMap.continuous rE hrE
    (fun _ => rfl) (common_residual_split c hc.le cov hcov)
  change 0 < ((lawG.map rG).prod (lawE.map rE)) _
  rw [hgTransfer,heTransfer]
  exact sameSetHit_product_of_common_splits γG γG volume γE νG' νE' .rfl .rfl he' he hsG hsE W hW hpos

#print axioms phase_gaussian_sameSet
end Green17.PrefixHitting
