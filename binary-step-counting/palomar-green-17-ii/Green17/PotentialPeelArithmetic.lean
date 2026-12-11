module
public import Green17.AgreementMasks

/-! Exact deterministic bookkeeping of the gain on one successful step. -/
public section
namespace Green17

/-- A half-γ² energy drop and quarter-γ² restriction loss still raise the
normalized potential by a quarter-γ². -/
theorem peel_and_restrict_potential_gain {C γ s E G G' newPotential : ℝ}
    (hE : 0 < E) (hpeel : G' ≤ G-γ^2*E/2)
    (hrestrict : (C*s-G')/E-γ^2/4 ≤ newPotential) :
    (C*s-G)/E+γ^2/4 ≤ newPotential := by
  have H : (C*s-G)/E+γ^2/2 ≤ (C*s-G')/E := by
    apply (le_div_iff₀ hE).2
    have hcancel : (C*s-G)/E*E = C*s-G := div_mul_cancel₀ _ hE.ne'
    rw [add_mul, hcancel]
    nlinarith
  linarith

/-- Accumulate guaranteed deterministic potential gains across a finite
sequence of completed steps. -/
theorem potential_gain_iterate (N : ℕ) (Φ : ℕ → ℝ) (r : ℝ)
    (hΦ : ∀ n < N, Φ n + r ≤ Φ (n+1)) :
    Φ 0 + (N : ℝ)*r ≤ Φ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hb := ih (fun n hn => hΦ n (Nat.lt_succ_of_lt hn))
      have hc := hΦ N (Nat.lt_succ_self N)
      push_cast
      linarith

end Green17
