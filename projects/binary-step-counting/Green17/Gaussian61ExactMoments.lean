module
public import Green17.Gaussian61ActualLaw
public import Green17.FiniteIIDGaussianMoments
public import Mathlib.Probability.Independence.Integration

public section
open MeasureTheory ProbabilityTheory WithLp
open scoped Topology BigOperators
namespace Green17.GaussianCounting
open Green17 PhaseHaar

set_option backward.isDefEq.respectTransparency false

theorem gaussian61Sample_eval_map (n : ℕ) (k : Gaussian61Block n) :
    (gaussian61SampleLaw n).map (fun x : Gaussian61Sample n => x k) =
      (ternaryPhaseProbability : Measure ternaryPhaseSupport) := by
  unfold gaussian61SampleLaw
  simpa only [measure_univ,Finset.prod_const_one,one_smul] using
    (Measure.pi_map_eval (fun _ : Gaussian61Block n => (ternaryPhaseProbability : Measure ternaryPhaseSupport)) k)

theorem gaussian61Sample_eval_integral (n : ℕ) (k : Gaussian61Block n)
    (g : ternaryPhaseSupport → ℂ) :
    (∫ x : Gaussian61Sample n, g (x k) ∂gaussian61SampleLaw n) =
      ∑ x : ternaryPhaseSupport, ((ternaryPhaseProbability : Measure ternaryPhaseSupport).real {x} : ℂ) * g x := by
  have h : Measurable (fun x : Gaussian61Sample n => x k) := measurable_pi_apply k
  rw [← integral_map h.aemeasurable (measurable_of_finite _).aestronglyMeasurable,
    gaussian61Sample_eval_map n k, integral_fintype Integrable.of_finite]
  simp only [Complex.real_smul]

@[expose] noncomputable def selectStar (c : Bool) (z : ℂ) : ℂ := if c then star z else z

theorem gaussian61SampleMoment (n : ℕ) (c : Bool) (i j : Fin 3)
    (k l : Gaussian61Block n) :
    (∫ x : Gaussian61Sample n,
      orientedScore k.2 ((x k).val i) * selectStar c (orientedScore l.2 ((x l).val j)) ∂gaussian61SampleLaw n) =
      if k = l ∧ c then covarianceBlock k.2 i j else 0 := by
  classical
  by_cases h : k = l
  · subst l
    rw [gaussian61Sample_eval_integral n k
      (fun y => orientedScore k.2 (y.val i) * selectStar c (orientedScore k.2 (y.val j)))]
    cases c
    · simpa only [Bool.false_eq_true,and_false,ite_false,selectStar] using orientedScore_pseudo k.2 i j
    · simpa only [and_true,eq_self,ite_true,selectStar] using orientedScore_covariance k.2 i j
  · simp only [h,false_and,ite_false]
    let D : Measure ternaryPhaseSupport := ternaryPhaseProbability
    let f (x : ternaryPhaseSupport) := orientedScore k.2 (x.val i)
    let g (x : ternaryPhaseSupport) := selectStar c (orientedScore l.2 (x.val j))
    have hi : iIndepFun (fun (b : Gaussian61Block n) (x : Gaussian61Sample n) => x b) (gaussian61SampleLaw n) :=
      iIndepFun_pi (μ := fun _ : Gaussian61Block n => D) (X := fun _ => id) (fun _ => aemeasurable_id)
    have hf : Measurable f := measurable_of_finite _
    have hg : Measurable g := measurable_of_finite _
    have hi' := (hi.indepFun h).comp hf hg
    have e := hi'.integral_fun_mul_eq_mul_integral
      (measurable_of_finite _).aestronglyMeasurable (measurable_of_finite _).aestronglyMeasurable
    change (∫ x : Gaussian61Sample n, f (x k) * g (x l) ∂gaussian61SampleLaw n) = 0
    change (∫ x : Gaussian61Sample n, (f ∘ fun x => x k) x * (g ∘ fun x => x l) x ∂gaussian61SampleLaw n) = 0
    rw [e]
    change (∫ x : Gaussian61Sample n, f (x k) ∂gaussian61SampleLaw n) *
      (∫ x : Gaussian61Sample n, g (x l) ∂gaussian61SampleLaw n) = 0
    rw [gaussian61Sample_eval_integral n k f]
    change (∑ x : ternaryPhaseSupport, ((ternaryPhaseProbability : Measure ternaryPhaseSupport).real {x} : ℂ)
      * orientedScore k.2 (x.val i)) * _ = 0
    rw [orientedScore_mean,zero_mul]

/-- The actual centered real Gaussian solves the covariance specification
of the complex law. Registering both moments rules out nonproper
interpretations of the same Hermitian matrix. -/
@[expose] noncomputable def gaussian61RealSecond (n : ℕ) (i j : Gaussian61RealIndex n) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Gaussian61RealIndex n), x i * x j ∂(gaussian61RealLaw n : Measure (EuclideanSpace ℝ (Gaussian61RealIndex n)))

@[expose] noncomputable def gaussian61ComplexSecond (n : ℕ) (c : Bool)
    (i j : Fin 3) (k l : Gaussian61Block n) : ℂ :=
  let R := gaussian61RealSecond n ((i,k),false) ((j,l),false)
  let I := gaussian61RealSecond n ((i,k),true) ((j,l),true)
  let F := gaussian61RealSecond n ((i,k),false) ((j,l),true)
  let G := gaussian61RealSecond n ((i,k),true) ((j,l),false)
  if c then ⟨R+I,G-F⟩ else ⟨R-I,F+G⟩

theorem gaussian61ComplexSecond_exact (n : ℕ) (c : Bool)
    (i j : Fin 3) (k l : Gaussian61Block n) :
    gaussian61ComplexSecond n c i j k l =
      if k = l ∧ c then covarianceBlock k.2 i j else 0 := by
  rw [← gaussian61SampleMoment n c i j k l]
  have H (a b : Gaussian61RealIndex n) : gaussian61RealSecond n a b =
      ∫ x, scoreVector x a * scoreVector x b ∂gaussian61SampleLaw n :=
    finiteIIDGaussian_second (gaussian61SampleLaw n) scoreVector a b
  unfold gaussian61ComplexSecond
  simp only [H]
  rw [integral_fintype Integrable.of_finite]
  cases c <;> apply Complex.ext <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,Complex.re_sum,Complex.im_sum,Complex.re_ofReal_mul,
      Complex.im_ofReal_mul,selectStar,Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
      Complex.ofReal_re,Complex.ofReal_im,scoreVector,ofLp_toLp,integral_fintype Integrable.of_finite,smul_eq_mul,Complex.real_smul] <;>
    simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib] <;>
    apply Finset.sum_congr rfl <;> intro a _ <;> ring

instance gaussian61Real_isGaussian (n : ℕ) :
    IsGaussian (gaussian61RealLaw n : Measure (EuclideanSpace ℝ (Gaussian61RealIndex n))) :=
  finiteIIDGaussian_isGaussian _ _

theorem gaussian61Real_centered (n : ℕ) (a : Gaussian61RealIndex n) :
    (∫ x : EuclideanSpace ℝ (Gaussian61RealIndex n), x a ∂(gaussian61RealLaw n : Measure (EuclideanSpace ℝ (Gaussian61RealIndex n)))) = 0 :=
  finiteIIDGaussian_centered _ _ a

#print axioms gaussian61ComplexSecond_exact
end Green17.GaussianCounting
