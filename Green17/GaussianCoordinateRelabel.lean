module
public import Green17.GaussianCoordinateGroups
public import Mathlib.MeasureTheory.Constructions.Cylinders

public section
open MeasureTheory ProbabilityTheory WithLp
namespace Green17.SymmetricChaos

@[expose] def coordinateRelabel (f : ℕ → ℕ) (x : ℕ → ℝ) : ℕ → ℝ :=
  fun n => x (f n)

theorem measurable_coordinateRelabel (f : ℕ → ℕ) : Measurable (coordinateRelabel f) :=
  Measurable.of_eval (fun n => measurable_pi_apply (f n))

theorem gaussianCoordinateLaws_relabel (ν : ProbabilityMeasure (ℕ → ℝ)) (K : ℕ → ℕ → ℝ)
    (hν : HasGaussianCoordinateLaws ν K) (f : ℕ → ℕ) :
    HasGaussianCoordinateLaws (ν.map (coordinateRelabel f)) (fun a b => K (f a) (f b)) := by
  intro J _ _ g
  let G (x : ℕ → ℝ) : EuclideanSpace ℝ J := toLp 2 (fun j => x (g j))
  have hG : Measurable G := (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun j => measurable_pi_apply (g j))
  change ((ν : Measure (ℕ → ℝ)).map (coordinateRelabel f)).map G = _
  rw [Measure.map_map hG (measurable_coordinateRelabel f)]
  exact hν J (f ∘ g)

theorem gaussianCoordinateLaws_unique (ν μ : ProbabilityMeasure (ℕ → ℝ)) (K : ℕ → ℕ → ℝ)
    (hν : HasGaussianCoordinateLaws ν K) (hμ : HasGaussianCoordinateLaws μ K) : ν = μ := by
  classical
  apply Subtype.ext
  change (ν : Measure (ℕ → ℝ)) = (μ : Measure (ℕ → ℝ))
  letI : IsProbabilityMeasure (ν : Measure (ℕ → ℝ)) := ν.property
  letI : IsProbabilityMeasure (μ : Measure (ℕ → ℝ)) := μ.property
  refine ext_of_generate_finite (measurableCylinders (fun _ : ℕ => ℝ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ (by simp)
  intro s hs
  obtain ⟨J,A,hA,rfl⟩ := (mem_measurableCylinders s).mp hs
  let g (x : ℕ → ℝ) : EuclideanSpace ℝ J := toLp 2 (fun j => x j.val)
  have hg : Measurable g := (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun j => measurable_pi_apply j.val)
  let e := MeasurableEquiv.toLp 2 (J → ℝ)
  have hpre : cylinder J A = g ⁻¹' (e.symm ⁻¹' A) := by ext x; rfl
  have heq : (ν : Measure (ℕ → ℝ)).map g = (μ : Measure (ℕ → ℝ)).map g :=
    (hν J Subtype.val).trans (hμ J Subtype.val).symm
  rw [hpre,← Measure.map_apply hg (e.symm.measurable hA),heq,
    Measure.map_apply hg (e.symm.measurable hA)]

/-- Two role catalogues with the same covariance after relabeling have the
same marginal law on the entire countable sequence. -/
theorem gaussianCoordinateLaws_relabel_same (ν : ProbabilityMeasure (ℕ → ℝ))
    (K : ℕ → ℕ → ℝ) (hν : HasGaussianCoordinateLaws ν K) (f g : ℕ → ℕ)
    (h : ∀ a b, K (f a) (f b) = K (g a) (g b)) :
    ν.map (coordinateRelabel f) = ν.map (coordinateRelabel g) := by
  have hK : (fun a b => K (f a) (f b)) = fun a b => K (g a) (g b) := funext fun a => funext (h a)
  apply gaussianCoordinateLaws_unique _ _ _ (gaussianCoordinateLaws_relabel ν K hν f)
  rw [hK]
  exact gaussianCoordinateLaws_relabel ν K hν g

#print axioms gaussianCoordinateLaws_relabel_same
end Green17.SymmetricChaos
