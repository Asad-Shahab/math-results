module
public import Green17.GaussianHaarClass
public import Green17.CompactShiftHitting
public import Green17.NeighborhoodSupport

/-! The finite Gaussian law has positive same-set hitting whenever its
covariance dominates a positive covariance on the common diagonal. -/
public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace Green17.GaussianPrefix

variable {ι : Type*} [Fintype ι]

/-- The projection from the flat Gaussian vector onto role `j`. -/
@[expose] def role (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3 × ι)) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => x (j,i))

omit [Fintype ι] in
theorem continuous_role (j : Fin 3) : Continuous (role (ι := ι) j) := by
  unfold role
  exact (PiLp.continuous_toLp 2 (β := fun _ : ι => ℝ)).comp
    (continuous_pi fun _ => (EuclideanSpace.proj _).continuous)

omit [Fintype ι] in
@[simp] theorem role_zero (j : Fin 3) :
    role (ι := ι) j 0 = 0 := by ext i; rfl

theorem gaussian_sameSet [DecidableEq ι] (c : ℝ) (hc : 0 < c)
    (S : Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ) (hS : (S - commonCov c).PosSemidef)
    (B : Set (EuclideanSpace ℝ ι)) (hm : MeasurableSet B) (hB : 0 < volume B) :
    0 < multivariateGaussian 0 S
      {x | role 0 x ∈ B ∧ role 1 x ∈ B ∧ role 2 x ∈ B} := by
  let E := EuclideanSpace ℝ ι
  let F := EuclideanSpace ℝ (Fin 3 × ι)
  let γ : Measure E := commonDraw c
  let ξ₀ : Measure F := multivariateGaussian 0 (S - commonCov c)
  let r : F → E × E × E := fun x => (role 0 x,role 1 x,role 2 x)
  let ξ : Measure (E × E × E) := ξ₀.map r
  have hr : Continuous r := (continuous_role 0).prodMk ((continuous_role 1).prodMk (continuous_role 2))
  have : IsProbabilityMeasure γ := commonDraw_isProbability c
  have : IsProbabilityMeasure ξ :=
    (Measure.isProbabilityMeasure_map_iff hr.measurable.aemeasurable).mpr inferInstance
  obtain ⟨hga,hag⟩ := commonDraw_ac_volume (ι := ι) c hc
  have hξ₀ : PrefixHitting.chargesNeighborhoods ξ₀ 0 := fun _ hU hu =>
    multivariateGaussian_zero_neighborhood_pos _ (hU.mem_nhds hu)
  have hξ : PrefixHitting.chargesNeighborhoods ξ (0,0,0) := by
    have h := PrefixHitting.chargesNeighborhoods_map ξ₀ r hr.measurable hr 0 hξ₀
    simpa [r] using h
  have hgB : 0 < γ B := by
    by_contra! h
    exact hB.ne' (hag (nonpos_iff_eq_zero.mp h))
  have hp := PrefixHitting.sameSetHit_common_add volume γ ξ hag
    (PrefixHitting.triple_zero_neighborhood ξ hξ) B hm hgB hga
  let D : Set (E × (E × E × E)) :=
    {q | q.2.1 + q.1 ∈ B ∧ q.2.2.1 + q.1 ∈ B ∧ q.2.2.2 + q.1 ∈ B}
  have hD : MeasurableSet D := (hm.preimage (by fun_prop)).inter
    ((hm.preimage (by fun_prop)).inter (hm.preimage (by fun_prop)))
  change 0 < (γ.prod ξ) D at hp
  rw [show γ.prod ξ = (γ.prod ξ₀).map (Prod.map id r) by
    simpa [ξ] using (Measure.map_prod_map γ ξ₀ measurable_id hr.measurable),
    Measure.map_apply (measurable_id.prodMap hr.measurable) hD] at hp
  let C : Set F := {x | role 0 x ∈ B ∧ role 1 x ∈ B ∧ role 2 x ∈ B}
  have hC : MeasurableSet C := (hm.preimage (continuous_role 0).measurable).inter
    ((hm.preimage (continuous_role 1).measurable).inter (hm.preimage (continuous_role 2).measurable))
  change 0 < multivariateGaussian 0 S C
  rw [← common_residual_split c hc.le S hS, Measure.map_apply (by fun_prop) hC]
  convert hp using 2
  ext q
  have hadd (j : Fin 3) : role j (repeatMap q.1 + q.2) = role j q.2 + q.1 := by
    ext i
    change q.1 i + q.2 (j,i) = q.2 (j,i) + q.1 i
    exact add_comm _ _
  change (role 0 (repeatMap q.1 + q.2) ∈ B ∧ _ ∧ _) ↔ _
  simp only [hadd]
  rfl

#print axioms gaussian_sameSet
end Green17.GaussianPrefix
