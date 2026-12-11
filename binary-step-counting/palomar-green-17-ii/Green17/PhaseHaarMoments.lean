module
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Group.Integral

/-! Continuous characters of a probability Haar measure have exact indicator
moments, also for any compact phase-law subgroup. -/
public section
open MeasureTheory
namespace Green17.PhaseHaar

theorem integral_circleCharacter {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (χ : G →* Circle) :
    (∫ x, ((χ x : Circle) : ℂ) ∂μ) = @ite ℂ (χ = 1) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases hχ : χ = 1
  · subst χ
    simp
  · have hn : ∃ g, χ g ≠ 1 := by
      by_contra! h
      exact hχ (MonoidHom.ext h)
    obtain ⟨g,hg⟩ := hn
    simp only [ite_eq_right hχ]
    have hf : (fun x => ((χ (g * x) : Circle) : ℂ)) =
        (fun x => (χ g : ℂ) * (χ x : ℂ)) := by
      funext x
      simp
    have hh := MeasureTheory.integral_mul_left_eq_self (μ := μ) (fun x => (χ x : ℂ)) g
    rw [hf, integral_const_mul] at hh
    have he : (χ g : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hg (Circle.coe_eq_one.mp h))
    apply (mul_eq_zero.mp _).resolve_left he
    rw [sub_mul, one_mul, hh, sub_self]

#print axioms integral_circleCharacter
end Green17.PhaseHaar
