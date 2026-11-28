module
public import Green17.Gaussian61DiscreteTransfer
public import Green17.Gaussian61ExactMoments
public import Mathlib.MeasureTheory.Measure.RegularityCompacts

public section
open MeasureTheory Set
namespace Green17.GaussianCounting

/-- Bhangale–Khot–Liu–Minzer, Conjecture 6.1 (arXiv:2608.17365v1):
a uniform same-set bound for the centered proper complex Gaussian with
the two conjugate blocks of Equation (18), independently in each coordinate.
An indicator function is represented by its measurable true-set. -/
theorem bklm_conjecture_6_1 :
    ∀ α : ℝ, 0 < α → ∃ β : ℝ, 0 < β ∧
      ∀ (n : ℕ) (A : Set (Gaussian61Row n)), MeasurableSet A →
        α ≤ (gaussian61MarginalLaw n : Measure (Gaussian61Row n)).real A →
        β ≤ (gaussian61JointLaw n : Measure (Fin 3 → Gaussian61Row n)).real (tripleEvent A) := by
  intro α hα
  obtain ⟨β,hβ,hDisc⟩ := gaussian61DiscreteLaw_uniform (α/2) (by positivity)
  refine ⟨min (β/2) 1,lt_min (by positivity) zero_lt_one,?_⟩
  intro n A hA hDense
  by_cases hn : n = 0
  · subst n
    have hNe : A.Nonempty := by
      by_contra H
      rw [Set.not_nonempty_iff_eq_empty.mp H,measureReal_empty] at hDense
      exact hα.not_ge hDense
    have hu : A = univ := by
      obtain ⟨x,hx⟩ := hNe
      ext y
      have hxy : x = y := Subsingleton.elim _ _
      simp [← hxy,hx]
    have hv : tripleEvent (univ : Set (Gaussian61Row 0)) = univ := by ext x; simp [tripleEvent]
    rw [hu,hv]
    change min (β/2) 1 ≤ ((gaussian61JointLaw 0 : Measure (Fin 3 → Gaussian61Row 0)) univ).toReal
    rw [measure_univ,ENNReal.toReal_one]
    exact min_le_right _ _
  · exact (min_le_left _ _).trans (weakLimit_counting_bound
      (gaussian61DiscreteLaw n) (gaussian61JointLaw n) (gaussian61MarginalLaw n)
      (gaussian61DiscreteLaw_tendsto n) (gaussian61JointLaw_role n)
      α β hα hβ (hDisc n (Nat.pos_of_ne_zero hn)) A hA hDense)

#print axioms bklm_conjecture_6_1
end Green17.GaussianCounting
