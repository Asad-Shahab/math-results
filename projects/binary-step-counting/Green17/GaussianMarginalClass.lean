module
public import Green17.GaussianSameSet
public import Green17.CommonShiftNullClass

/-! The actual one-role Gaussian marginal has the Lebesgue null sets. -/
public section
open MeasureTheory ProbabilityTheory
namespace Green17.GaussianPrefix

theorem gaussian_role_ac_volume {ι : Type*} [Fintype ι] [DecidableEq ι] (j : Fin 3)
    (c : ℝ) (hc : 0 < c) (cov : Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ)
    (hcov : (cov - commonCov c).PosSemidef) :
    ((multivariateGaussian 0 cov).map (role j) ≪ volume) ∧
    (volume ≪ (multivariateGaussian 0 cov).map (role j)) := by
  let R := multivariateGaussian 0 (cov - commonCov c)
  let C := commonDraw (ι := ι) c
  have : IsProbabilityMeasure C := commonDraw_isProbability c
  have hr := (continuous_role (ι := ι) j).measurable
  have h : (multivariateGaussian 0 cov).map (role j) =
      (R.prod C).map (fun q => role j q.1 + q.2) := by
    rw [← common_residual_split c hc.le cov hcov,Measure.map_map hr (by fun_prop)]
    rw [show R.prod C = (C.prod R).map Prod.swap from (Measure.prod_swap (μ := C) (ν := R)).symm]
    rw [Measure.map_map (by fun_prop) measurable_swap]
    congr 1
    funext q
    ext k
    change q.1 k + q.2 (j,k) = q.2 (j,k) + q.1 k
    exact add_comm _ _
  rw [h]
  obtain ⟨h1,h2⟩ := commonDraw_ac_volume (ι := ι) c hc
  exact PrefixHitting.map_common_add_ac_reference R volume C _ hr h1 h2

#print axioms gaussian_role_ac_volume
end Green17.GaussianPrefix
