module
public import Green17.SwapTerminationArithmetic

/-! Exact finite branching probability for successful adaptive steps. -/
public section
open scoped BigOperators
namespace Green17
open Classical

/-- Probability of reaching the horizon without a failed transition.
Stopping early is an absorbing success rather than an extra restriction. -/
@[expose] noncomputable def adaptiveSuccessMass {State Z : Type*} [Fintype Z]
    (p : State → Z → ℝ) (step : State → Z → State)
    (stop : State → Prop) (good : State → Z → Prop) : ℕ → State → ℝ
  | 0, _ => 1
  | n+1, s => if stop s then 1 else
      ∑ z, if good s z then p s z * adaptiveSuccessMass p step stop good n (step s z) else 0

theorem adaptiveSuccessMass_bounds {State Z : Type*} [Fintype Z]
    (p : State → Z → ℝ) (step : State → Z → State)
    (stop : State → Prop) (good : State → Z → Prop)
    (hp : ∀ s z, 0 ≤ p s z) (hp₁ : ∀ s, ∑ z, p s z = 1)
    (n : ℕ) (s : State) :
    0 ≤ adaptiveSuccessMass p step stop good n s ∧ adaptiveSuccessMass p step stop good n s ≤ 1 := by
  induction n generalizing s with
  | zero => exact ⟨zero_le_one,le_rfl⟩
  | succ n ih =>
    rw [adaptiveSuccessMass]
    split
    · exact ⟨zero_le_one,le_rfl⟩
    constructor
    · apply Finset.sum_nonneg
      intro z _
      split
      · exact mul_nonneg (hp s z) (ih (step s z)).1
      · exact le_rfl
    · rw [← hp₁ s]
      apply Finset.sum_le_sum
      intro z _
      split
      · exact mul_le_of_le_one_right (hp s z) (ih (step s z)).2
      · exact hp s z

/-- Exact lower bound from a uniform success chance on the invariant set. -/
theorem adaptiveSuccessMass_ge_pow {State Z : Type*} [Fintype Z]
    (p : State → Z → ℝ) (step : State → Z → State) (stop : State → Prop)
    (good : State → Z → Prop) (Inv : State → Prop) (b : ℝ)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1) (hp : ∀ s z, 0 ≤ p s z)
    (hstep : ∀ s, Inv s → ¬ stop s → b ≤ ∑ z, if good s z then p s z else 0)
    (hInv : ∀ s z, Inv s → ¬ stop s → good s z → Inv (step s z))
    (n : ℕ) (s : State) (hs : Inv s) :
    b^n ≤ adaptiveSuccessMass p step stop good n s := by
  induction n generalizing s with
  | zero => simp [adaptiveSuccessMass]
  | succ n ih =>
    rw [adaptiveSuccessMass]
    split
    · exact pow_le_one₀ hb hb₁
    · rename_i hstop
      calc
        _ = b*b^n := by rw [pow_succ']
        _ ≤ (∑ z, if good s z then p s z else 0)*b^n :=
          mul_le_mul_of_nonneg_right (hstep s hs hstop) (pow_nonneg hb _)
        _ = ∑ z, (if good s z then p s z else 0)*b^n := Finset.sum_mul _ _ _
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro z _
          by_cases h : good s z
          · simp only [h,ite_true]
            exact mul_le_mul_of_nonneg_left (ih _ (hInv s z hs hstop h)) (hp s z)
          · simp [h]

end Green17
