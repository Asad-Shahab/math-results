module

public import Green17.Finite

/-! A checked reduction to the sequences used in the written compactness argument. -/

public section

open Filter

namespace Green17

/-- If diagonal-included supersaturation fails, there are dense counterexamples with
dimensions tending to infinity and normalized triple counts tending to zero. -/
theorem bad_sequence_of_not_diagonalIncluded (h : ¬ DiagonalIncludedSupersaturation) :
    ∃ α : ℝ, 0 < α ∧
      ∃ N : ℕ → ℕ, (∀ m, m ≤ N m) ∧
        ∃ A : ∀ m, Finset (F3 (N m)), ∀ m,
          α * (3 : ℝ) ^ N m ≤ ((A m).card : ℝ) ∧
            (numRestrictedAPsWithDiagonal (A m) : ℝ) <
              (1 / ((m : ℝ) + 1)) * (6 : ℝ) ^ N m := by
  classical
  have hα : ∃ α : ℝ, 0 < α ∧ ¬ (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ A : Finset (F3 n), α * 3 ^ n ≤ (A.card : ℝ) →
        c * 6 ^ n ≤ (numRestrictedAPsWithDiagonal A : ℝ)) := by
    by_contra hn
    apply h
    intro α ha
    by_contra hc
    exact hn ⟨α, ha, hc⟩
  obtain ⟨α, ha, hnone⟩ := hα
  have hstep : ∀ m : ℕ, ∃ n : ℕ, ∃ A : Finset (F3 n), m ≤ n ∧
      α * (3 : ℝ) ^ n ≤ (A.card : ℝ) ∧
      (numRestrictedAPsWithDiagonal A : ℝ) < (1 / ((m : ℝ) + 1)) * (6 : ℝ) ^ n := by
    intro m
    by_contra hm
    apply hnone
    refine ⟨1 / ((m : ℝ) + 1), by positivity, eventually_atTop.2 ⟨m, ?_⟩⟩
    intro n hmn A hA
    by_contra hbad
    exact hm ⟨n, A, hmn, hA, lt_of_not_ge hbad⟩
  choose N A hN hA hbound using hstep
  exact ⟨α, ha, N, hN, A, fun m => ⟨hA m, hbound m⟩⟩

end Green17
