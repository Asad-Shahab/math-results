module
public import Green17.CoordinateLinearRelation

public section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped InnerProductSpace RealInnerProductSpace ProbabilityTheory
namespace Green17.SymmetricChaos

variable (ν : ProbabilityMeasure (ℕ → ℝ)) (K : ℕ → ℕ → ℝ) (hν : HasGaussianCoordinateLaws ν K)

include hν in
theorem gaussianCoordinate_memLp (n : ℕ) :
    MemLp (fun x : ℕ → ℝ => x n) 2 (ν : Measure (ℕ → ℝ)) := by
  let f (x : ℕ → ℝ) : EuclideanSpace ℝ Unit := toLp 2 (fun _ => x n)
  have hf : Measurable f := (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun _ => measurable_pi_apply n)
  let M : Matrix Unit Unit ℝ := Matrix.of fun _ _ => K n n
  let L := EuclideanSpace.proj (𝕜 := ℝ) ()
  have h : MemLp L 2 (multivariateGaussian (0 : EuclideanSpace ℝ Unit) M) :=
    L.comp_memLp' IsGaussian.memLp_two_id
  rw [← hν Unit (fun _ => n)] at h
  exact h.comp_of_map hf.aemeasurable

include hν in
theorem gaussianCoordinate_mean_zero (n : ℕ) :
    (∫ x : ℕ → ℝ, x n ∂(ν : Measure (ℕ → ℝ))) = 0 := by
  let f (x : ℕ → ℝ) : EuclideanSpace ℝ Unit := toLp 2 (fun _ => x n)
  have hf : Measurable f := (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun _ => measurable_pi_apply n)
  let L := EuclideanSpace.proj (𝕜 := ℝ) ()
  change (∫ x, L (f x) ∂(ν : Measure (ℕ → ℝ))) = _
  have hm : (ν : Measure (ℕ → ℝ)).map f =
      multivariateGaussian (0 : EuclideanSpace ℝ Unit) (Matrix.of fun _ _ => K n n) :=
    hν Unit (fun _ => n)
  rw [← integral_map hf.aemeasurable L.continuous.measurable.aestronglyMeasurable,
    hm, ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_multivariateGaussian,map_zero]

@[expose] noncomputable def gaussianCoordinateL2 (n : ℕ) :
    (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ :=
  (gaussianCoordinate_memLp ν K hν n).toLp _

theorem gaussianCoordinateL2_ae (n : ℕ) :
    (gaussianCoordinateL2 ν K hν n : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))]
      fun x => x n :=
  (gaussianCoordinate_memLp ν K hν n).coeFn_toLp

theorem gaussianCoordinateL2_inner
    (hps : ∀ f : Bool → ℕ, (Matrix.of (fun a b => K (f a) (f b))).PosSemidef)
    (a b : ℕ) :
    ⟪gaussianCoordinateL2 ν K hν a, gaussianCoordinateL2 ν K hν b⟫_ℝ = K a b := by
  rw [L2.inner_def]
  have H := gaussianCoordinateLaws_covariance ν K hν hps a b
  rw [covariance_eq_sub (gaussianCoordinate_memLp ν K hν a) (gaussianCoordinate_memLp ν K hν b),
    gaussianCoordinate_mean_zero ν K hν a,gaussianCoordinate_mean_zero ν K hν b,
    zero_mul,sub_zero] at H
  rw [← H]
  apply integral_congr_ae
  filter_upwards [gaussianCoordinateL2_ae ν K hν a,gaussianCoordinateL2_ae ν K hν b] with x ha hb
  rw [ha,hb,Real.inner_apply]
  simp [Pi.mul_apply,mul_comm]

#print axioms gaussianCoordinateL2_inner
end Green17.SymmetricChaos
