module

public import Green17.FinalCounting

/-! A proof of the fixed-density counting clause of Ben Green #17, using the
exact statement and names from the independent Challenge module. -/
public section

open Filter
namespace Green17

theorem green_17.parts.ii :
    ∀ α : ℝ, 0 < α → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset (F3 n),
      α * 3 ^ n ≤ (A.card : ℝ) → c * 6 ^ n ≤ (numRestrictedAPs A : ℝ) :=
  fixedDensityCounting

#print axioms green_17.parts.ii
end Green17
