module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push

/-! Uniform score increments, independent of dimension and of the
starting function within a fixed positive swap band. -/
public section
namespace Green17

theorem sqrt_mul_boost_le {ξ : ℝ} (hξ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1) :
    1+ξ/4 ≤ √(1+ξ) := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by linarith)]
  have h := mul_nonneg hξ (sub_nonneg.mpr hξ₁)
  nlinarith

theorem normalized_score_uniform_boost {a s t y ξ e : ℝ}
    (ha : 0 < a) (has : a ≤ s) (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1)
    (he : 0 ≤ e) (heb : e ≤ a*ξ/16)
    (ht : s-e ≤ t) (hy : 0 ≤ y) (hboost : (1+ξ)*t^2 ≤ y^2) :
    s+e ≤ y := by
  have he₂ : e ≤ a/2 := by
    have H := mul_le_mul_of_nonneg_left hξ₁ ha.le
    linarith
  have ht₂ : a/2 ≤ t := by linarith
  have ht₀ : 0 ≤ t := by linarith
  have hroot : √(1+ξ)*t ≤ y := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hy
    rwa [mul_pow,Real.sq_sqrt (by linarith)]
  have hmul := mul_le_mul_of_nonneg_right (sqrt_mul_boost_le hξ.le hξ₁) ht₀
  have hgood : s+e ≤ (1+ξ/4)*t := by
    have hh := mul_le_mul_of_nonneg_left ht₂ (show 0 ≤ ξ/4 by positivity)
    nlinarith only [hh,ht,heb]
  exact hgood.trans (hmul.trans hroot)

theorem positive_score_band_descent (P : ℝ → Prop)
    (a endScore d : ℝ) (hd : 0 < d)
    (hbase : ∀ s, endScore ≤ s → P s)
    (hstep : ∀ s, a ≤ s → s < endScore → P (s+d) → P s) : P a := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((endScore-a)/d)
  have h0 : endScore ≤ a + (N:ℝ)*d := by
    have h := (div_lt_iff₀ hd).mp hN
    linarith
  have fall (k : ℕ) : ∀ s, a ≤ s → endScore ≤ s+(k:ℝ)*d → P s := by
    induction k with
    | zero =>
      intro s _ hs
      apply hbase
      simpa using hs
    | succ k ih =>
      intro s hs hS
      by_cases ht : endScore ≤ s
      · exact hbase s ht
      · apply hstep s hs (lt_of_not_ge ht)
        apply ih (s+d) (by linarith)
        push_cast at hS
        linarith
  exact fall N a le_rfl h0

end Green17
#print axioms Green17.normalized_score_uniform_boost
#print axioms Green17.positive_score_band_descent
