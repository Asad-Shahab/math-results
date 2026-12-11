module
public import Green17.AdaptiveActionLaw

/-! Fix one stopping time after averaging initial colors. Selecting a
time separately for each color would not preserve the needed joint law. -/
public section
open scoped BigOperators
namespace Green17

theorem exists_averaged_firstStopMass_ge {State Z C : Type*}
    [Fintype Z] [Fintype C]
    (p : State → Z → ℝ) (step : State → Z → State) (stop : State → Prop)
    (good : State → Z → Prop) (initial : C → State) (μ : C → ℝ)
    (hμ : ∀ c, 0 ≤ μ c) (hμ₁ : ∑ c, μ c = 1)
    (N : ℕ) (hstop : ∀ c, stopsBy step stop good N (initial c)) (B : ℝ)
    (hb : ∀ c, B ≤ adaptiveSuccessMass p step stop good N (initial c)) :
    ∃ t ≤ N, B/(N+1 : ℝ) ≤ ∑ c, μ c * firstStopMass p step stop good t (initial c) := by
  let F (c : C) (t : ℕ) := firstStopMass p step stop good t (initial c)
  have H (c : C) : B ≤ ∑ t ∈ Finset.range (N+1), F c t := by
    rw [← adaptiveSuccessMass_eq_sum_firstStopMass p step stop good N (initial c) (hstop c)]
    exact hb c
  have hg : B ≤ ∑ t ∈ Finset.range (N+1), ∑ c, μ c * F c t := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have ha : B = ∑ c, μ c * B := by rw [← Finset.sum_mul,hμ₁,one_mul]
    exact ha.le.trans (Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (H c) (hμ c))
  by_contra! bad
  have ht : (∑ t ∈ Finset.range (N+1), ∑ c, μ c * F c t) <
      ∑ _t ∈ Finset.range (N+1), B/(N+1 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.nonempty_range_add_one
      (fun t ht => bad t (Nat.le_of_lt_succ (Finset.mem_range.mp ht)))
  have hN : (N+1 : ℝ) ≠ 0 := by positivity
  simp [Finset.sum_const,nsmul_eq_mul,Nat.cast_add,hN,mul_comm (N+1 : ℝ)] at ht
  exact (not_lt_of_ge hg) ht

end Green17
#print axioms Green17.exists_averaged_firstStopMass_ge
