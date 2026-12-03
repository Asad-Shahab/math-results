module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

public section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ProbabilityTheory
namespace Green17.SymmetricChaos

/-- All restrictions, including repeated labels, have the specified finite
Gaussian laws. -/
abbrev HasGaussianCoordinateLaws (ν : ProbabilityMeasure (ℕ → ℝ)) (K : ℕ → ℕ → ℝ) :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (f : J → ℕ),
    (ν.map (fun x => toLp 2 (fun j => x (f j))) : Measure (EuclideanSpace ℝ J)) =
      multivariateGaussian 0 (Matrix.of (fun a b => K (f a) (f b)))

variable (ν : ProbabilityMeasure (ℕ → ℝ)) (K : ℕ → ℕ → ℝ)
    (hν : HasGaussianCoordinateLaws ν K)

include hν

theorem gaussianCoordinateLaws_isGaussianProcess {T : Type} (f : T → ℕ) :
    IsGaussianProcess (fun j (x : ℕ → ℝ) => x (f j)) (ν : Measure (ℕ → ℝ)) := by
  classical
  constructor
  intro s
  let g (x : ℕ → ℝ) : EuclideanSpace ℝ s := toLp 2 (fun j => x (f j.val))
  have hg : Continuous g := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)
  have hmap : (ν : Measure (ℕ → ℝ)).map g =
      multivariateGaussian 0 (Matrix.of (fun a b : s => K (f a.val) (f b.val))) :=
    hν s (fun j => f j.val)
  refine ⟨(Measurable.of_eval fun j => measurable_pi_apply (f j.val)).aemeasurable,?_⟩
  change IsGaussian ((ν : Measure (ℕ → ℝ)).map ((EuclideanSpace.equiv s ℝ) ∘ g))
  rw [← Measure.map_map (by fun_prop) hg.measurable,hmap]
  infer_instance

theorem gaussianCoordinateLaws_covariance
    (hps : ∀ (f : Bool → ℕ), (Matrix.of (fun a b => K (f a) (f b))).PosSemidef)
    (a b : ℕ) :
    cov[fun x : ℕ → ℝ => x a, fun x : ℕ → ℝ => x b; (ν : Measure (ℕ → ℝ))] = K a b := by
  let f : Bool → ℕ := fun u => if u then b else a
  let g (x : ℕ → ℝ) : EuclideanSpace ℝ Bool := toLp 2 (fun j => x (f j))
  have hg : Continuous g := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)
  have hmap : (ν : Measure (ℕ → ℝ)).map g =
      multivariateGaussian 0 (Matrix.of (fun a b => K (f a) (f b))) := hν Bool f
  have hval := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ Bool)) (hps f) false true
  rw [← hmap, covariance_map] at hval
  · exact hval
  · exact (EuclideanSpace.proj false).continuous.aemeasurable.aestronglyMeasurable
  · exact (EuclideanSpace.proj true).continuous.aemeasurable.aestronglyMeasurable
  · exact hg.measurable.aemeasurable

/-- Vanishing cross covariance makes entire coordinate groups independent,
not just any chosen finite subfamilies. -/
theorem gaussianCoordinateLaws_indep_groups {T : Type} {S : T → Type}
    (hps : ∀ (f : Bool → ℕ), (Matrix.of (fun a b => K (f a) (f b))).PosSemidef)
    (f : ∀ t, S t → ℕ)
    (hz : ∀ t t', t ≠ t' → ∀ (a : S t) (b : S t'), K (f t a) (f t' b) = 0) :
    iIndepFun (fun t (x : ℕ → ℝ) j => x (f t j)) (ν : Measure (ℕ → ℝ)) := by
  let g (j : Σ t, S t) := f j.1 j.2
  have h := gaussianCoordinateLaws_isGaussianProcess ν K hν g
  refine h.iIndepFun_of_covariance_eq_zero (fun _ _ => (measurable_pi_apply _).aemeasurable)
    (fun t t' ht a b => ?_)
  rw [gaussianCoordinateLaws_covariance ν K hν hps]
  exact hz t t' ht a b

#print axioms gaussianCoordinateLaws_indep_groups
end Green17.SymmetricChaos
