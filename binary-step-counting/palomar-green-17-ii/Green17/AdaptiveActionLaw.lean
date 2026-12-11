module
public import Green17.AdaptiveStoppingTime
public import Mathlib.Algebra.BigOperators.Fin

/-! Put the adaptive stopping event on the original (unconditioned)
independent action space. A nonnegative terminal statistic then dominates
its contribution to the unconditional expectation. -/
public section
open scoped BigOperators
namespace Green17
open Classical

@[expose] def actionWordConsEquiv (Z : Type*) (n : ℕ) :
    (Fin (n+1) → Z) ≃ Z × (Fin n → Z) where
  toFun a := (a 0, fun j => a j.succ)
  invFun a := Fin.cons a.1 a.2
  left_inv a := by
    funext j
    exact Fin.cases (by simp) (fun k => by simp) j
  right_inv a := by ext <;> simp

@[expose] def isFirstStopOnWord {State Z : Type*}
    (step : State → Z → State) (stop : State → Prop) (good : State → Z → Prop) :
    (t : ℕ) → State → (Fin t → Z) → Prop
  | 0, s, _ => stop s
  | t+1, s, a => ¬stop s ∧ good s (a 0) ∧
      isFirstStopOnWord step stop good t (step s (a 0)) (fun j => a j.succ)

theorem firstStopMass_eq_actionWordSum {State Z : Type*} [Fintype Z]
    (q : Z → ℝ) (step : State → Z → State) (stop : State → Prop)
    (good : State → Z → Prop) (t : ℕ) (s : State) :
    firstStopMass (fun _ => q) step stop good t s =
      ∑ a : Fin t → Z, if isFirstStopOnWord step stop good t s a
        then ∏ j, q (a j) else 0 := by
  induction t generalizing s with
  | zero =>
    simp only [firstStopMass, isFirstStopOnWord, Finset.univ_eq_empty,
      Finset.prod_empty, Fintype.sum_unique]
  | succ t ih =>
    rw [firstStopMass]
    rw [Fintype.sum_equiv (actionWordConsEquiv Z t) _
      (fun a => if ¬stop s ∧ good s a.1 ∧
        isFirstStopOnWord step stop good t (step s a.1) a.2
        then q a.1 * ∏ j, q (a.2 j) else 0) (fun a => by
          simp [actionWordConsEquiv, isFirstStopOnWord, Fin.prod_univ_succ] <;> split <;> simp [*])]
    rw [Fintype.sum_prod_type]
    by_cases hs : stop s
    · simp [hs]
    · rw [ite_eq_right hs]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : good s z
      · simp only [hs, not_false_eq_true, hz, true_and, ite_true, ih]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        split <;> simp [*]
      · simp [hz]

theorem firstStopMass_mul_le_actionWordExpectation {State Z : Type*} [Fintype Z]
    (q : Z → ℝ) (step : State → Z → State) (stop : State → Prop)
    (good : State → Z → Prop) (t : ℕ) (s : State) (L : ℝ)
    (F : (Fin t → Z) → ℝ) (hq : ∀ z, 0 ≤ q z) (hF : ∀ a, 0 ≤ F a)
    (hstop : ∀ a, isFirstStopOnWord step stop good t s a → L ≤ F a) :
    firstStopMass (fun _ => q) step stop good t s * L ≤
      ∑ a : Fin t → Z, (∏ j, q (a j)) * F a := by
  rw [firstStopMass_eq_actionWordSum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  have hq' : 0 ≤ ∏ j, q (a j) := Finset.prod_nonneg fun j _ => hq (a j)
  by_cases ha : isFirstStopOnWord step stop good t s a
  · simpa only [ha, ite_true] using mul_le_mul_of_nonneg_left (hstop a ha) hq'
  · simpa only [ha, ite_false, zero_mul] using mul_nonneg hq' (hF a)

end Green17
#print axioms Green17.firstStopMass_eq_actionWordSum
#print axioms Green17.firstStopMass_mul_le_actionWordExpectation
