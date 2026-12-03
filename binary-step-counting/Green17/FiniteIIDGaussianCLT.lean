module
public import Green17.GaussianRoleMarginal
public import Green17.GaussianFrequency
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.MeasureTheory.Measure.LevyConvergence

public section
open Filter MeasureTheory ProbabilityTheory WithLp Matrix
open scoped Topology BigOperators RealInnerProductSpace
namespace Green17.GaussianCounting
open Green17

variable {A J : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A]
variable [MeasurableSingletonClass A] [Fintype J] [DecidableEq J]
variable (μ : Measure A) [IsProbabilityMeasure μ]
variable (Y : A → EuclideanSpace ℝ J)

@[expose] noncomputable def finiteIIDGaussianMatrix : Matrix J A ℝ :=
  fun j a => Real.sqrt (μ.real {a}) * Y a j

@[expose] noncomputable def finiteIIDGaussianLaw : ProbabilityMeasure (EuclideanSpace ℝ J) :=
  ⟨(stdGaussian (EuclideanSpace ℝ A)).map (matrixEuclideanMap (finiteIIDGaussianMatrix μ Y)),
    (Measure.isProbabilityMeasure_map_iff
      (matrixEuclideanMap (finiteIIDGaussianMatrix μ Y)).continuous.aemeasurable).mpr inferInstance⟩

@[expose] noncomputable def finiteIIDSum (n : ℕ) (x : Fin n → A) : EuclideanSpace ℝ J :=
  (Real.sqrt (n : ℝ))⁻¹ • ∑ i, Y (x i)

@[expose] noncomputable def finiteIIDSumLaw (n : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ J) :=
  ⟨(Measure.pi fun _ : Fin n => μ).map (finiteIIDSum Y n),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance⟩

theorem finiteIIDSumLaw_charFun (n : ℕ) (t : EuclideanSpace ℝ J) :
    charFun (finiteIIDSumLaw μ Y n : Measure _) t =
      (charFun (μ.map (fun a => ⟪Y a,t⟫)) ((Real.sqrt (n : ℝ))⁻¹))^n := by
  change charFun ((Measure.pi fun _ : Fin n => μ).map (finiteIIDSum Y n)) t = _
  rw [charFun_apply,integral_map (measurable_of_finite _).aemeasurable (by fun_prop),charFun_apply,
    integral_map (measurable_of_finite _).aemeasurable (by fun_prop)]
  have H (x : Fin n → A) : Complex.exp ((⟪finiteIIDSum Y n x,t⟫ : ℝ) * Complex.I) =
      ∏ i : Fin n, Complex.exp (((⟪Y (x i),t⟫ : ℝ) * (Real.sqrt n)⁻¹ : ℝ) * Complex.I) := by
    rw [← Complex.exp_sum]
    congr 1
    simp only [finiteIIDSum,real_inner_smul_left,sum_inner,Complex.ofReal_mul,Complex.ofReal_sum,
      Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [H]
  simpa only [Fintype.card_fin,Real.inner_apply,mul_comm] using (integral_fintype_prod_eq_pow (ι := Fin n) (μ := μ)
    (fun a => Complex.exp (((⟪Y a,t⟫ : ℝ) * (Real.sqrt n)⁻¹ : ℝ) * Complex.I)))

theorem finiteIIDGaussianLaw_charFun (t : EuclideanSpace ℝ J) :
    charFun (finiteIIDGaussianLaw μ Y : Measure _) t =
      Complex.exp (-(∫ a, (⟪Y a,t⟫ : ℝ)^2 ∂μ) / 2) := by
  let L := matrixEuclideanMap (finiteIIDGaussianMatrix μ Y)
  have hpair (x : EuclideanSpace ℝ A) : ⟪L x,t⟫ = ⟪x,L.adjoint t⟫ :=
    (L.adjoint_inner_right x t).symm
  have hComponent (a : A) : (L.adjoint t) a = Real.sqrt (μ.real {a}) * (⟪Y a,t⟫ : ℝ) := by
    unfold L
    rw [matrixEuclideanMap_adjoint]
    change (∑ j, (Real.sqrt (μ.real {a}) * Y a j) * t j) = _
    simp only [PiLp.inner_apply,Real.inner_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hn : ‖L.adjoint t‖^2 = ∫ a, (⟪Y a,t⟫ : ℝ)^2 ∂μ := by
    rw [PiLp.norm_sq_eq_of_L2, integral_fintype Integrable.of_finite]
    apply Finset.sum_congr rfl
    intro a _
    rw [hComponent, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt measureReal_nonneg,smul_eq_mul]
  change charFun ((stdGaussian (EuclideanSpace ℝ A)).map L) t = _
  calc
    _ = charFun (stdGaussian (EuclideanSpace ℝ A)) (L.adjoint t) := by
      rw [charFun_apply,charFun_apply,integral_map L.continuous.aemeasurable (by fun_prop)]
      simp only [hpair]
    _ = _ := by
      have hn' := congrArg Complex.ofReal hn
      rw [Complex.ofReal_pow] at hn'
      rw [charFun_stdGaussian,hn']


/-- A finite, centered distribution has a multivariate (possibly singular)
Gaussian limit. The independent normal coordinate construction fixes
the full law, not just the nonsingular components. -/
theorem finiteIIDSumLaw_tendsto_gaussian
    (hμ : ∀ a, 0 < μ.real {a}) (hY : ∫ a, Y a ∂μ = 0) :
    Tendsto (finiteIIDSumLaw μ Y) atTop (𝓝 (finiteIIDGaussianLaw μ Y)) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  simp only [finiteIIDSumLaw_charFun,finiteIIDGaussianLaw_charFun]
  let p (a : A) : ℝ := ⟪Y a,t⟫
  let v : ℝ := ∫ a, (p a)^2 ∂μ
  have hp : ∫ a, p a ∂μ = 0 := by
    change (∫ a, p a ∂μ) = 0
    have H : p = fun a => innerSL ℝ t (Y a) := by
      funext a
      exact real_inner_comm _ _
    rw [H,(innerSL ℝ t).integral_comp_comm Integrable.of_finite,hY,map_zero]
  have hv : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  rcases hv.eq_or_lt with hzero | hpos
  · have hZ (a : A) : p a = 0 := by
      have H : μ.real {a} * (p a)^2 ≤ v := by
        unfold v
        rw [integral_fintype Integrable.of_finite]
        simp only [smul_eq_mul]
        exact Finset.single_le_sum (s := Finset.univ) (f := fun z : A => μ.real {z} * (p z)^2)
          (fun _ _ => mul_nonneg measureReal_nonneg (sq_nonneg _)) (Finset.mem_univ a)
      by_contra ha
      have hgt := mul_pos (hμ a) (sq_pos_of_ne_zero ha)
      linarith
    have H : μ.map p = Measure.dirac (0 : ℝ) := by
      rw [show p = fun _ => 0 from funext hZ,Measure.map_const]
      simp
    simp only [p] at H
    rw [show (∫ a, (⟪Y a,t⟫ : ℝ)^2 ∂μ) = 0 from hzero.symm]
    simp [H,charFun_dirac]
  · let s := Real.sqrt v
    have hs : 0 < s := Real.sqrt_pos_of_pos hpos
    let X (a : A) := p a/s
    have hX : AEMeasurable X μ := (measurable_of_finite _).aemeasurable
    have h0 : ∫ a, X a ∂μ = 0 := by rw [show (fun a => X a) = fun a => p a/s from rfl,integral_div,hp,zero_div]
    have hh : ∫ a, (X a)^2 ∂μ = 1 := by
      simp only [X,div_pow,integral_div]
      rw [show s^2 = v from Real.sq_sqrt hv]
      exact div_self hpos.ne'
    have H := tendsto_charFun_inv_sqrt_mul_pow hX h0 hh s
    have he (n : ℕ) : charFun (μ.map X) ((Real.sqrt n)⁻¹ * s) =
        charFun (μ.map p) ((Real.sqrt n)⁻¹) := by
      let g (x : ℝ) := s⁻¹ * x
      have hg : Measurable g := by fun_prop
      have hXeq : X = g ∘ p := by funext a; simp [X,g,div_eq_mul_inv,mul_comm]
      rw [hXeq,← Measure.map_map hg (measurable_of_finite _),charFun_map_mul]
      congr 1
      field_simp
    simp_rw [he] at H
    have hS : (s : ℂ)^2 = (v : ℂ) := by exact_mod_cast (Real.sq_sqrt hv)
    rw [hS] at H
    exact H

#print axioms finiteIIDSumLaw_tendsto_gaussian
end Green17.GaussianCounting
