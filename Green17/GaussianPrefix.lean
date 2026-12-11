module
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Tactic.Positivity
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! Splitting a finite Gaussian covariance into an independent common part
and a possibly singular residual. -/
public section
open scoped BigOperators Topology MatrixOrder Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory Set
namespace Green17
namespace GaussianPrefix

theorem stdGaussian_open_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (stdGaussian E).IsOpenPosMeasure := by
  let b := stdOrthonormalBasis ℝ E
  let κ : Measure ℝ := gaussianReal 0 1
  have : κ.IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' (μ := 0) (v := 1) (by norm_num)).isOpenPosMeasure
  rw [stdGaussian_eq_map_pi_orthonormalBasis b]
  have hf : Continuous (fun x : Fin (Module.finrank ℝ E) → ℝ => ∑ i, x i • b i) := by fun_prop
  have hsurj : Function.Surjective (fun x : Fin (Module.finrank ℝ E) → ℝ => ∑ i, x i • b i) :=
    fun x => ⟨(b.repr x).ofLp,b.sum_repr x⟩
  exact hf.isOpenPosMeasure_map hsurj

theorem stdGaussian_scaled_open_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (c : ℝ) (hc : c ≠ 0) : ((stdGaussian E).map (fun x => c • x)).IsOpenPosMeasure := by
  have := stdGaussian_open_pos (E := E)
  refine Continuous.isOpenPosMeasure_map (by fun_prop) ?_
  intro x
  refine ⟨c⁻¹ • x,?_⟩
  change c • (c⁻¹ • x) = x
  rw [smul_smul, mul_inv_cancel₀ hc, one_smul]

theorem multivariateGaussian_zero_neighborhood_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) {U : Set (EuclideanSpace ℝ ι)} (hU : U ∈ 𝓝 0) :
    0 < multivariateGaussian 0 S U := by
  have := stdGaussian_open_pos (E := EuclideanSpace ℝ ι)
  obtain ⟨U',hsub,hopen,hzero⟩ := mem_nhds_iff.mp hU
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hp : 0 < stdGaussian (EuclideanSpace ℝ ι) (A ⁻¹' U') :=
    (hopen.preimage A.continuous).measure_pos _ ⟨0, by simpa [A] using hzero⟩
  have hmap : multivariateGaussian 0 S U' =
      stdGaussian (EuclideanSpace ℝ ι) (A ⁻¹' U') := by
    unfold multivariateGaussian
    simp only [zero_add]
    rw [Measure.map_apply A.continuous.measurable hopen.measurableSet]
  rw [← hmap] at hp
  exact hp.trans_le (measure_mono hsub)

theorem multivariateGaussian_zero_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S R : Matrix ι ι ℝ) (hS : S.PosSemidef) (hR : R.PosSemidef) :
    multivariateGaussian 0 (S+R) =
      (multivariateGaussian 0 S).conv (multivariateGaussian 0 R) := by
  apply Measure.ext_of_charFun
  funext x
  rw [charFun_conv,charFun_multivariateGaussian (hS.add hR),
    charFun_multivariateGaussian hS,charFun_multivariateGaussian hR,← Complex.exp_add]
  congr 1
  rw [Matrix.add_mulVec, dotProduct_add, Complex.ofReal_add]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  ring

theorem multivariateGaussian_covariance_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S C : Matrix ι ι ℝ) (hC : C.PosSemidef) (hR : (S-C).PosSemidef) :
    multivariateGaussian 0 S =
      (multivariateGaussian 0 C).conv (multivariateGaussian 0 (S-C)) := by
  rw [← multivariateGaussian_zero_add _ _ hC hR]
  congr 1
  abel


section CommonCopy

variable {J ι : Type*} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]

/-- Copies a single Euclidean draw into every role. -/
@[expose] noncomputable def repeatMap : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (J × ι) :=
  (show EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ (J × ι) from {
    toFun := fun x => WithLp.toLp 2 (fun i => x i.2)
    map_add' := by intro x y; ext i; rfl
    map_smul' := by intro c x; ext i; rfl }).toContinuousLinearMap

omit [DecidableEq J] [DecidableEq ι] in
@[simp] theorem repeatMap_apply (x : EuclideanSpace ℝ ι) (i : J × ι) :
    repeatMap x i = x i.2 := rfl

@[expose] def copyMatrix : Matrix (J × ι) ι ℝ :=
  Matrix.of fun i a => if i.2 = a then 1 else 0

/-- The covariance of one common draw, copied into all roles. -/
@[expose] noncomputable def commonCov (c : ℝ) : Matrix (J × ι) (J × ι) ℝ :=
  c • (copyMatrix * (copyMatrix (J := J) (ι := ι)).conjTranspose)

omit [DecidableEq J] in
theorem commonCov_posSemidef (c : ℝ) (hc : 0 ≤ c) :
    (commonCov (J := J) (ι := ι) c).PosSemidef :=
  (Matrix.posSemidef_self_mul_conjTranspose copyMatrix).smul hc

omit [Fintype J] [DecidableEq J] in
theorem commonCov_apply (c : ℝ) (i j : J × ι) :
    commonCov c i j = c * (if i.2 = j.2 then 1 else 0) := by
  unfold commonCov
  simp [copyMatrix,Matrix.mul_apply,Finset.sum_ite_eq]

@[expose] noncomputable def commonDraw (c : ℝ) : Measure (EuclideanSpace ℝ ι) :=
  (stdGaussian (EuclideanSpace ℝ ι)).map (fun x => √c • x)

omit [DecidableEq ι] in
theorem commonDraw_open_pos (c : ℝ) (hc : 0 < c) :
    (commonDraw (ι := ι) c).IsOpenPosMeasure :=
  stdGaussian_scaled_open_pos _ (Real.sqrt_pos.mpr hc).ne'

theorem map_scaled_repeat_eq_common (c : ℝ) (hc : 0 ≤ c) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (√c • (repeatMap (J := J) (ι := ι))) =
      multivariateGaussian 0 (commonCov (J := J) (ι := ι) c) := by
  let L := √c • (repeatMap (J := J) (ι := ι))
  change (stdGaussian (EuclideanSpace ℝ ι)).map L = _
  have hC := commonCov_posSemidef (J := J) (ι := ι) c hc
  apply IsGaussian.ext
  · change (∫ x, x ∂((stdGaussian (EuclideanSpace ℝ ι)).map L)) =
      (∫ x, x ∂(multivariateGaussian 0 (commonCov (J := J) (ι := ι) c)))
    rw [L.integral_id_map IsGaussian.integrable_id,integral_id_stdGaussian,
      integral_id_multivariateGaussian,map_zero]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (J × ι) ℝ).toBasis fun i j => ?_
    rw [ContinuousLinearMap.toBilinForm_apply,ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov,covarianceBilin_apply_eq_cov]
    have hcoord (i : J × ι) :
        (fun u => inner ℝ ((EuclideanSpace.basisFun (J × ι) ℝ).toBasis i) u) =
          (fun u : EuclideanSpace ℝ (J × ι) => u i) := by
      funext u
      change inner ℝ ((EuclideanSpace.basisFun (J × ι) ℝ) i) u = _
      simp [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
    rw [hcoord,hcoord,covariance_eval_multivariateGaussian hC,covariance_map]
    · have hL (i : J × ι) : (fun u : EuclideanSpace ℝ (J × ι) => u i) ∘ L =
          fun z : EuclideanSpace ℝ ι => √c * z i.2 := by
        funext z
        rfl
      rw [hL,hL,covariance_const_mul_left,covariance_const_mul_right]
      rw [← multivariateGaussian_zero_one,covariance_eval_multivariateGaussian Matrix.PosSemidef.one,
        Matrix.one_apply,commonCov_apply]
      by_cases h : i.2 = j.2 <;> simp [h,← pow_two,Real.sq_sqrt hc]
    · exact (EuclideanSpace.proj i).continuous.aemeasurable.aestronglyMeasurable
    · exact (EuclideanSpace.proj j).continuous.aemeasurable.aestronglyMeasurable
    · exact L.continuous.aemeasurable
    all_goals exact IsGaussian.memLp_two_id


theorem repeat_commonDraw_eq_common (c : ℝ) (hc : 0 ≤ c) :
    (commonDraw (ι := ι) c).map (repeatMap (J := J) (ι := ι)) =
      multivariateGaussian 0 (commonCov (J := J) (ι := ι) c) := by
  unfold commonDraw
  rw [Measure.map_map (repeatMap (J := J) (ι := ι)).continuous.measurable (by fun_prop),
    ← map_scaled_repeat_eq_common c hc]
  congr 1

/-- Covariance dominance yields the exact law of independent C and R on a
product space, followed by the coordinatewise sum (C,…,C)+R. -/
theorem common_residual_split (c : ℝ) (hc : 0 ≤ c) (S : Matrix (J × ι) (J × ι) ℝ)
    (hR : (S-commonCov c).PosSemidef) :
    ((commonDraw (ι := ι) c).prod (multivariateGaussian 0 (S-commonCov c))).map
      (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ (J × ι) => repeatMap q.1 + q.2) =
      multivariateGaussian 0 S := by
  let U := commonDraw (ι := ι) c
  let R := multivariateGaussian 0 (S-commonCov c)
  let D := repeatMap (J := J) (ι := ι)
  have : IsProbabilityMeasure U := by
    unfold U commonDraw
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have h : (U.map D).prod R = (U.prod R).map (Prod.map D id) := by
    simpa only [Measure.map_id] using
      (Measure.map_prod_map U R D.continuous.measurable measurable_id)
  rw [multivariateGaussian_covariance_split S (commonCov c) (commonCov_posSemidef c hc) hR,
    ← repeat_commonDraw_eq_common c hc, Measure.conv]
  change _ = ((U.map D).prod R).map _
  rw [h, Measure.map_map (by fun_prop) (D.continuous.measurable.prodMap measurable_id)]
  rfl

/-- This witness has an independent full-support common draw and a residual
which hits every zero-neighborhood, even if its covariance is singular. -/
theorem common_residual_split_with_support (c : ℝ) (hc : 0 < c)
    (S : Matrix (J × ι) (J × ι) ℝ) (hR : (S-commonCov c).PosSemidef) :
    ∃ μ : Measure (EuclideanSpace ℝ ι), ∃ ν : Measure (EuclideanSpace ℝ (J × ι)),
      μ.IsOpenPosMeasure ∧ (∀ U : Set (EuclideanSpace ℝ (J × ι)), U ∈ 𝓝 0 → 0 < ν U) ∧
      (μ.prod ν).map (fun q => repeatMap q.1 + q.2) = multivariateGaussian 0 S :=
  ⟨commonDraw c, multivariateGaussian 0 (S-commonCov c), commonDraw_open_pos c hc,
    fun _ hU => multivariateGaussian_zero_neighborhood_pos _ hU,
    common_residual_split c hc.le S hR⟩


omit [DecidableEq ι] in
theorem commonDraw_isGaussian (c : ℝ) : IsGaussian (commonDraw (ι := ι) c) := by
  change IsGaussian ((stdGaussian (EuclideanSpace ℝ ι)).map
    (√c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)))
  infer_instance

omit [DecidableEq ι] in
theorem commonDraw_isProbability (c : ℝ) : IsProbabilityMeasure (commonDraw (ι := ι) c) := by
  unfold commonDraw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem common_residual_indep (c : ℝ) (S : Matrix (J × ι) (J × ι) ℝ) :
    IndepFun (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ (J × ι) => q.1) (fun q => q.2)
      ((commonDraw (ι := ι) c).prod (multivariateGaussian 0 (S-commonCov c))) := by
  have : IsProbabilityMeasure (commonDraw (ι := ι) c) := commonDraw_isProbability c
  exact indepFun_prod measurable_id measurable_id

#print axioms common_residual_split_with_support
#print axioms common_residual_indep

end CommonCopy
#print axioms map_scaled_repeat_eq_common
#print axioms stdGaussian_open_pos
#print axioms multivariateGaussian_zero_neighborhood_pos
#print axioms multivariateGaussian_covariance_split
end GaussianPrefix
end Green17

