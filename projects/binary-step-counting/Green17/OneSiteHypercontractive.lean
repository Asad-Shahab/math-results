module
public import Green17.ReverseSubsampleVariance

/-! Elementary one-site real fourth-moment hypercontractivity with a
uniform small noise parameter. -/
public section
open scoped BigOperators
namespace Green17

theorem oneSite_centered_quartic_bound {X : Type*} [Fintype X]
    (μ φ : X → ℝ) (a b θ : ℝ)
    (hmass : ∑ x, μ x = 1) (hzero : ∑ x, μ x*φ x = 0)
    (hunit : ∑ x, μ x*(φ x)^2 = 1)
    (hθ : 0 ≤ θ) (hθs : θ ≤ 1/4)
    (h3 : θ* |∑ x, μ x*(φ x)^3| ≤ 1)
    (h4 : θ^2*(∑ x, μ x*(φ x)^4) ≤ 1) :
    ∑ x, μ x*(a+θ*b*φ x)^4 ≤ (a^2+b^2)^2 := by
  let m3 := ∑ x, μ x*(φ x)^3
  let m4 := ∑ x, μ x*(φ x)^4
  have hE : ∑ x, μ x*(a+θ*b*φ x)^4 =
      a^4+6*a^2*θ^2*b^2+4*a*θ^3*b^3*m3+θ^4*b^4*m4 := by
    have hx (x : X) : μ x*(a+θ*b*φ x)^4 =
        a^4*μ x + (4*a^3*θ*b)*(μ x*φ x) + (6*a^2*θ^2*b^2)*(μ x*(φ x)^2) +
        (4*a*θ^3*b^3)*(μ x*(φ x)^3) + (θ^4*b^4)*(μ x*(φ x)^4) := by ring
    simp_rw [hx]
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,hmass,hzero,hunit,mul_zero,mul_one,add_zero, m3,m4]
  have hc : 2 * |a| * |b|^3 ≤ a^2*b^2+b^4 := by
    have h := mul_nonneg (sq_nonneg (|a|-|b|)) (sq_nonneg b)
    have hb : |b|^3 = |b| * b^2 := by rw [pow_succ',sq_abs]
    have hs : (|a|-|b|)^2*b^2 = a^2*b^2 - 2 * |a| * |b|^3+b^4 := by
      rw [hb]
      calc
        _ = (|a|^2 - 2* |a| * |b| + |b|^2)*b^2 := by ring
        _ = _ := by rw [sq_abs,sq_abs]; ring
    rw [hs] at h
    linarith
  have hC : 4*a*θ^3*b^3*m3 ≤ 2*θ^2*(a^2*b^2+b^4) := by
    have hk : 0 ≤ 4*θ^2* (|a| * |b|^3) := by positivity
    calc
      _ ≤ |4*a*θ^3*b^3*m3| := le_abs_self _
      _ = (4*θ^2*(|a| * |b|^3))*(θ* |m3|) := by
        simp only [abs_mul,abs_pow,abs_of_nonneg hθ,show |(4:ℝ)|=4 by norm_num]
        ring
      _ ≤ 4*θ^2*(|a| * |b|^3) := mul_le_of_le_one_right hk h3
      _ = 2*θ^2*(2* |a| * |b|^3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
  have hD : θ^4*b^4*m4 ≤ θ^2*b^4 := by
    calc
      _ = (θ^2*b^4)*(θ^2*m4) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h4
  have hθ2 : θ^2 ≤ 1/16 := by nlinarith [mul_nonneg hθ (sub_nonneg.mpr hθs)]
  rw [hE]
  calc
    _ ≤ a^4+(8*θ^2)*(a^2*b^2)+(3*θ^2)*b^4 := by nlinarith only [hC,hD]
    _ ≤ a^4+2*(a^2*b^2)+b^4 := by
      have h1 : (8*θ^2)*(a^2*b^2) ≤ 2*(a^2*b^2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : (3*θ^2)*b^4 ≤ b^4 :=
        mul_le_of_le_one_left (by positivity : 0 ≤ b^4) (by linarith)
      exact add_le_add (add_le_add le_rfl h1) h2
    _ = _ := by ring

theorem exists_oneSite_centered_noise {X : Type*} [Fintype X]
    (μ φ : X → ℝ) (hmass : ∑ x, μ x = 1) (hzero : ∑ x, μ x*φ x = 0)
    (hunit : ∑ x, μ x*(φ x)^2 = 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ a b : ℝ, ∑ x, μ x*(a+θ*b*φ x)^4 ≤ (a^2+b^2)^2 := by
  let m3 := ∑ x, μ x*(φ x)^3
  let m4 := ∑ x, μ x*(φ x)^4
  let D := 4+|m3|+|m4|
  let θ := D⁻¹
  have hD : 0 < D := by dsimp only [D]; linarith [abs_nonneg m3,abs_nonneg m4]
  have hθ : 0 < θ := inv_pos.mpr hD
  have hθs : θ ≤ 1/4 := by
    dsimp only [θ]
    simpa only [one_div] using (inv_le_inv₀ hD (by norm_num : 0 < (4:ℝ))).2
      (by dsimp only [D]; linarith [abs_nonneg m3,abs_nonneg m4])
  have h3 : θ* |m3| ≤ 1 := by
    change D⁻¹ * |m3| ≤ _
    rw [← div_eq_inv_mul]
    exact (div_le_one hD).2 (by dsimp only [D]; linarith [abs_nonneg m3,abs_nonneg m4])
  have h4 : θ^2*m4 ≤ 1 := by
    have H : θ* |m4| ≤ 1 := by
      change D⁻¹ * |m4| ≤ _
      rw [← div_eq_inv_mul]
      exact (div_le_one hD).2 (by dsimp only [D]; linarith [abs_nonneg m3,abs_nonneg m4])
    calc
      _ ≤ θ^2* |m4| := mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
      _ = θ*(θ* |m4|) := by ring
      _ ≤ θ*1 := mul_le_mul_of_nonneg_left H hθ.le
      _ ≤ 1 := by linarith
  exact ⟨θ,hθ,by linarith,fun a b => oneSite_centered_quartic_bound μ φ a b θ hmass hzero hunit hθ.le hθs h3 h4⟩

end Green17
#print axioms Green17.exists_oneSite_centered_noise
