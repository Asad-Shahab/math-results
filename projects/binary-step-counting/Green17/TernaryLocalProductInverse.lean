module
public import Green17.LocalToProductWitness
public import Green17.SwapBandStep
public import Green17.TernaryUnitPhaseWitness

/-! Unconditional local inverse theorem for the exact ternary progression law. -/
public section
open scoped BigOperators
namespace Green17
open Classical

theorem ternary_correlation_productWitness (ε : ℝ) (hε : 0 < ε) :
    ∃ l d μ : ℝ, 0 < l ∧ l < 1 ∧ 0 < d ∧ 0 < μ ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (f g h : (I → Sym3) → ℂ),
        (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
        ε ≤ ‖tensorCorr ternaryBaseMass g f h‖ →
        μ ≤ ∑ b : BernoulliRestriction I Sym3,
          if hasWordProductOverlap symUniform (maskSlice (fun i => b.1 i = true) f b.2) d
          then bernoulliRestrictionMass l symUniform b else 0 :=
  ternary_correlation_productWitness_of_swapInverse qualitativeSwapInverse ε hε

theorem ternary_correlation_unitPhaseWitness (ε : ℝ) (hε : 0 < ε) :
    ∃ l d μ : ℝ, 0 < l ∧ l < 1 ∧ 0 < d ∧ 0 < μ ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (f g h : (I → Sym3) → ℂ),
        (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
        ε ≤ ‖tensorCorr ternaryBaseMass g f h‖ →
        μ ≤ ∑ b : BernoulliRestriction I Sym3,
          if hasWordUnitPhaseOverlap symUniform (maskSlice (fun i => b.1 i = true) f b.2) d
          then bernoulliRestrictionMass l symUniform b else 0 :=
  ternary_correlation_unitPhaseWitness_of_swapInverse qualitativeSwapInverse ε hε

end Green17
#print axioms Green17.ternary_correlation_productWitness
#print axioms Green17.ternary_correlation_unitPhaseWitness
