module
public import Green17.SwapIterationProbability

/-! What the exact finite potential iteration implies at termination. -/
public section
namespace Green17

/-- After t successful steps, the normalized score can lose at most 1/C;
once t γ²/4 ≥ 2 it improves by at least 1/C. -/
theorem swap_terminal_score {C score₀ score residual γ : ℝ} (t : ℕ)
    (hC : 0 < C) (hr : 0 ≤ residual)
    (h : C*score₀-1+(t:ℝ)*(γ^2/4) ≤ C*score-residual) :
    score₀-1/C ≤ score ∧
      (2 ≤ (t:ℝ)*(γ^2/4) → score₀+1/C ≤ score) := by
  have ht : 0 ≤ (t : ℝ)*(γ^2/4) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sq_nonneg _) (by norm_num))
  have h1 : 1/C*C = 1 := div_mul_cancel₀ _ hC.ne'
  constructor
  · apply le_of_mul_le_mul_right _ hC
    rw [sub_mul,h1]
    nlinarith
  · intro h2
    apply le_of_mul_le_mul_right _ hC
    rw [add_mul,h1]
    nlinarith

/-- Geometric retained-energy lower bound along any successful trajectory. -/
theorem retained_energy_iterate (N : ℕ) (E : ℕ → ℝ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hstep : ∀ j < N, κ*E j ≤ E (j+1)) :
    κ^N * E 0 ≤ E N := by
  induction N with
  | zero => simp
  | succ N ih =>
      have h := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
      calc
        _ = κ*(κ^N*E 0) := by rw [pow_succ]; ring
        _ ≤ κ*E N := mul_le_mul_of_nonneg_left h hκ
        _ ≤ _ := hstep N (Nat.lt_succ_self _)

end Green17
