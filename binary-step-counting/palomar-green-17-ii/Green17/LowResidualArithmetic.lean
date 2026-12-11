module
public import Green17.SchmidtFactorBound

/-! Fully explicit constants for the low-swap residual case. -/
public section
open scoped BigOperators
namespace Green17

/-- If the off-diagonal contribution is small, some nonnegligible singular
component has a much larger pure swap score. -/
theorem small_off_diagonal_select {K : Type*} [Fintype K]
    (p A : K → ℝ) (q δ : ℝ) (hq : 0 < q) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1-δ) (hp₁ : ∑ i, p i ≤ 1)
    (hA : ∀ i, 0 ≤ A i ∧ A i ≤ 1)
    (hdiag : (1-δ/3)*q ≤ ∑ i, p i^2 * A i) :
    ∃ i, δ*q/10 < p i ∧ (1+δ/2)*q ≤ A i := by
  by_contra! hn
  let U := δ*q/10 + (1-δ)*(1+δ/2)*q
  have hsmall : 0 ≤ δ*q/10 := by positivity
  have hlarge : 0 ≤ (1-δ)*(1+δ/2)*q := by
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hδ₁) (by linarith)) hq.le
  have hU : 0 ≤ U := add_nonneg hsmall hlarge
  have hloc (i : K) : p i ^ 2 * A i ≤ U*p i := by
    by_cases h : δ*q/10 < p i
    · have hA' : A i ≤ (1+δ/2)*q := (hn i h).le
      have hh := mul_le_mul (hp i).2 hA' (hA i).1 (sub_nonneg.mpr hδ₁)
      have ht : p i*A i ≤ U := by
        linarith [show U = δ*q/10 + (1-δ)*((1+δ/2)*q) by dsimp [U]; ring]
      calc
        _ = (p i*A i)*p i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ht (hp i).1
    · have hp' : p i ≤ δ*q/10 := le_of_not_gt h
      have hh := mul_le_mul hp' (hA i).2 (hA i).1 hsmall
      have ht : p i*A i ≤ U := by
        dsimp only [U]
        linarith
      calc
        _ = (p i*A i)*p i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ht (hp i).1
  have hsum : (∑ i, p i^2*A i) ≤ U := by
    calc
      _ ≤ ∑ i, U*p i := Finset.sum_le_sum fun i _ => hloc i
      _ = U*(∑ i,p i) := by rw [Finset.mul_sum]
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp₁ hU
  have hex : (1-δ/3)*q - U = (δ/15+δ^2/2)*q := by dsimp only [U]; ring
  have hpos : 0 < (δ/15+δ^2/2)*q := by positivity
  linarith

/-- Dropping an off-diagonal contribution smaller than δ q/4 leaves
at least (1-δ/3) q on the diagonal. -/
theorem low_residual_diagonal_bound {q δ d m : ℝ}
    (hm : m ≤ δ*q/4) (h : (1-δ/12)*q ≤ d+m) :
    (1-δ/3)*q ≤ d := by nlinarith

/-- If the off-diagonal contribution is large, doubling it raises the
swap value by a uniform relative amount. -/
theorem low_residual_phase_bound {q δ d m : ℝ}
    (hm : δ*q/4 ≤ m) (h : (1-δ/12)*q ≤ d+m) :
    (1+δ/6)*q ≤ d+2*m := by nlinarith

/-- A near-dominant Schmidt product with high product swap forces growth
on at least one side away from the 99% endpoint. -/
theorem dominant_product_gain {q a b : ℝ}
    (hq : 0 < q) (hq₁ : q ≤ 981/1000) (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hprod : (99:ℝ)/100*q ≤ a*b) :
    (1001:ℝ)/1000*q ≤ a ∨ (1001:ℝ)/1000*q ≤ b := by
  by_contra! hn
  have H := mul_le_mul hn.1.le hn.2.le hb (by positivity)
  have hqSq := mul_le_mul_of_nonneg_left hq₁ hq.le
  have H' : ((1001:ℝ)/1000*q)*((1001:ℝ)/1000*q) < (99:ℝ)/100*q := by
    nlinarith
  exact H'.not_ge (hprod.trans H)

end Green17
