module
public import Green17.GaussianCoordinateGroups

public section
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
namespace Green17.SymmetricChaos

/-- Entire prefix and tail processes are independent when every cross entry
of their joint Gaussian catalogue vanishes. Indices may overlap or repeat
within a group. -/
theorem gaussianCoordinateLaws_indep_prefix_tail
    (ν : ProbabilityMeasure (ℕ → ℝ)) (K : ℕ → ℕ → ℝ) (hν : HasGaussianCoordinateLaws ν K)
    (hps : ∀ (f : Bool → ℕ), (Matrix.of (fun a b => K (f a) (f b))).PosSemidef)
    {P T : Type} (pf : P → ℕ) (tail : T → ℕ)
    (hz : ∀ p t, K (pf p) (tail t) = 0) :
    IndepFun (fun (x : ℕ → ℝ) p => x (pf p)) (fun (x : ℕ → ℝ) t => x (tail t))
      (ν : Measure (ℕ → ℝ)) := by
  have h := gaussianCoordinateLaws_isGaussianProcess ν K hν (Sum.elim pf tail)
  have he : (fun j (x : ℕ → ℝ) => x (Sum.elim pf tail j)) =
      Sum.elim (fun p (x : ℕ → ℝ) => x (pf p)) (fun t (x : ℕ → ℝ) => x (tail t)) := by
    funext j x
    cases j <;> rfl
  rw [he] at h
  refine h.indepFun_of_covariance_eq_zero
    (fun p => (measurable_pi_apply (pf p)).aemeasurable)
    (fun t => (measurable_pi_apply (tail t)).aemeasurable) (fun p t => ?_)
  rw [gaussianCoordinateLaws_covariance ν K hν hps]
  exact hz p t

#print axioms gaussianCoordinateLaws_indep_prefix_tail
end Green17.SymmetricChaos
