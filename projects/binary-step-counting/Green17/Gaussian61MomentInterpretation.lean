module
public import Green17.Gaussian61ExactMoments

public section
open MeasureTheory ProbabilityTheory WithLp
namespace Green17.GaussianCounting

variable (n : ℕ)
local notation "E" => EuclideanSpace ℝ (Gaussian61RealIndex n)
local notation "M61" => (gaussian61RealLaw n : Measure E)
local notation "X" => (Fin 3 → Gaussian61Row n)

@[expose] noncomputable def complexCoordinateLinear (i : Fin 3) (k : Gaussian61Block n) : E →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) ((i,k),false)).prod (EuclideanSpace.proj (𝕜 := ℝ) ((i,k),true)))

theorem complexCoordinateLinear_apply (i : Fin 3) (k : Gaussian61Block n) (x : E) :
    complexCoordinateLinear n i k x = complexRoleRead x i k := rfl

theorem complexRoleRead_memLp (i : Fin 3) (k : Gaussian61Block n) :
    MemLp (fun x : E => complexRoleRead x i k) 2 M61 :=
  (IsGaussian.memLp_two_id (μ := M61)).continuousLinearMap_comp (complexCoordinateLinear n i k)

private theorem gaussian61_realProduct_integrable (a b : Gaussian61RealIndex n) :
    Integrable (fun x : E => x a * x b) M61 := by
  have h (a : Gaussian61RealIndex n) : MemLp (fun x : E => x a) 2 M61 := by
    let L : E →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) a
    change MemLp (fun x : E => L x) 2 M61
    exact (IsGaussian.memLp_two_id (μ := M61)).continuousLinearMap_comp L
  exact (h a).integrable_mul (h b)

/-- These are genuine complex expected products under the law used in the
counting conclusion, not merely proposed covariance parameters. -/
theorem gaussian61_expectedProduct (c : Bool) (i j : Fin 3) (k l : Gaussian61Block n) :
    (∫ z : X, z i k * selectStar c (z j l) ∂(gaussian61JointLaw n : Measure X)) =
      if k = l ∧ c then covarianceBlock k.2 i j else 0 := by
  rw [← gaussian61ComplexSecond_exact n c i j k l]
  have hZ : AEMeasurable (complexRoleRead (n := n)) M61 := (continuous_complexRoleRead n).aemeasurable
  let f (z : X) := z i k
  let g (z : X) := z j l
  have hf : Measurable f := (measurable_pi_apply k).comp (measurable_pi_apply i)
  have hgm : Measurable g := (measurable_pi_apply l).comp (measurable_pi_apply j)
  have hg : Measurable (fun z : X => z i k * selectStar c (z j l)) := by
    change Measurable (fun z => f z * selectStar c (g z))
    cases c <;> simp only [selectStar,Bool.false_eq_true,ite_false,ite_true]
    · exact hf.mul hgm
    · exact hf.mul (Complex.conjCLE.continuous.measurable.comp hgm)
  change (∫ z : X, _ ∂(M61).map (complexRoleRead (n := n))) = _
  rw [integral_map hZ hg.aestronglyMeasurable]
  have hR := complexRoleRead_memLp n i k
  have hP (c : Bool) : MemLp (fun x : E => selectStar c (complexRoleRead x j l)) 2 M61 := by
    cases c
    · exact complexRoleRead_memLp n j l
    · exact (complexRoleRead_memLp n j l).continuousLinearMap_comp
        Complex.conjCLE.toContinuousLinearMap
  have hInt : Integrable (fun x : E => complexRoleRead x i k * selectStar c (complexRoleRead x j l)) M61 :=
    hR.integrable_mul (hP c)
  have eR := (integral_re hInt).symm
  have eI := (integral_im hInt).symm
  simp only [RCLike.re_to_complex,RCLike.im_to_complex] at eR eI
  have hi := gaussian61_realProduct_integrable n
  cases c <;> apply Complex.ext
  · rw [eR]
    simp only [gaussian61ComplexSecond, Bool.false_eq_true,ite_false,selectStar,
      Complex.mul_re,complexRoleRead,RCLike.re_to_complex,gaussian61RealSecond]
    exact integral_sub (hi _ _) (hi _ _)
  · rw [eI]
    simp only [gaussian61ComplexSecond, Bool.false_eq_true,ite_false,selectStar,
      Complex.mul_im,complexRoleRead,RCLike.im_to_complex,gaussian61RealSecond]
    exact integral_add (hi _ _) (hi _ _)
  · rw [eR]
    simp only [gaussian61ComplexSecond,ite_true,selectStar,Complex.star_def,
      Complex.mul_re,complexRoleRead,RCLike.re_to_complex,Complex.conj_re,Complex.conj_im,
      mul_neg,sub_neg_eq_add,gaussian61RealSecond]
    exact integral_add (hi _ _) (hi _ _)
  · rw [eI]
    simp only [gaussian61ComplexSecond,ite_true,selectStar,Complex.star_def,
      Complex.mul_im,complexRoleRead,RCLike.im_to_complex,Complex.conj_re,Complex.conj_im,
      mul_neg,neg_add_eq_sub,gaussian61RealSecond]
    exact integral_sub (hi _ _) (hi _ _)

#print axioms gaussian61_expectedProduct
end Green17.GaussianCounting
