module
public import Green17.VotingBessel

/-! Finite conditional voting consistency (BKLM VI, §7.4). The squared-distance
argument works for votes in any bounded label domain with the quadratic
triangle inequality. -/
public section
open scoped BigOperators
namespace Green17
namespace VotingConsistency
open VotingBessel
variable {A I L : Type*} [Fintype A] [Fintype I] [DecidableEq I]

/-- Marginal audit: a bound on the observed weighted disagreement, together
with a bound on the number of distorted marginals, bounds total disagreement. -/
theorem loss_le_of_few_bad (m loss : I → ℝ) (p M H K : ℝ)
    (hp : 0 < p) (hm : ∀ i, 0 ≤ m i) (hl : ∀ i, 0 ≤ loss i ∧ loss i ≤ M)
    (hM : 0 ≤ M) (hH : ∑ i, m i * loss i ≤ H)
    (hbad : ((Finset.univ.filter fun i => m i < p).card : ℝ) ≤ K) :
    (∑ i, loss i) ≤ H / p + K * M := by
  classical
  let J := Finset.univ.filter (fun i => m i < p)
  have hj : ∑ i ∈ J, loss i ≤ K * M := calc
    _ ≤ ∑ _i ∈ J, M := Finset.sum_le_sum fun i _ => (hl i).2
    _ = (J.card : ℝ) * M := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hbad hM
  have hg : p * (∑ i ∈ Finset.univ \ J, loss i) ≤ H := calc
    _ = ∑ i ∈ Finset.univ \ J, p * loss i := Finset.mul_sum ..
    _ ≤ ∑ i ∈ Finset.univ \ J, m i * loss i := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : ¬ m i < p := by simpa [J] using (Finset.mem_sdiff.mp hi).2
      exact mul_le_mul_of_nonneg_right (le_of_not_gt hi') (hl i).1
    _ ≤ ∑ i, m i * loss i := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun i _ _ => mul_nonneg (hm i) (hl i).1)
    _ ≤ _ := hH
  have hg' := (le_div_iff₀ hp).2 (by simpa only [mul_comm p] using hg)
  have hj' := Finset.sum_sdiff (f := loss) (J.subset_univ)
  linarith

omit [DecidableEq I] in
/-- Coordinate-wise minimization and the quadratic triangle inequality bound
the observed disagreement between a reference label and a conditional vote. -/
theorem weighted_vote_loss (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) [DecidablePred E] (label : I → A → L)
    (ref vote : I → L) (distSq : L → L → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hd : 0 < avg w (indicator E))
    (htri : ∀ x y z, distSq x z ≤ 2 * (distSq x y + distSq z y))
    (hopt : ∀ i, avg w (fun a => indicator E a * bit b i a *
      distSq (vote i) (label i a)) ≤ avg w (fun a => indicator E a * bit b i a *
      distSq (ref i) (label i a)))
    (H : ℝ)
    (hH : (∑ i, avg w (fun a => indicator E a * bit b i a *
      distSq (ref i) (label i a))) ≤ avg w (indicator E) * H) :
    (∑ i, condMean w b E i * distSq (ref i) (vote i)) ≤ 4 * H := by
  let d := avg w (indicator E)
  let cost (v : I → L) (i : I) := avg w (fun a => indicator E a * bit b i a *
      distSq (v i) (label i a))
  have hlocal (i : I) : d * (condMean w b E i * distSq (ref i) (vote i)) ≤
      4 * cost ref i := by
    have hE (a : A) : 0 ≤ indicator E a * bit b i a :=
      mul_nonneg (by by_cases h : E a <;> simp [indicator, h])
        (by cases h : b i a <;> simp [bit, h])
    have hcmp := avg_mono w
      (fun a => indicator E a * bit b i a * distSq (ref i) (vote i))
      (fun a => indicator E a * bit b i a *
        (2 * (distSq (ref i) (label i a) + distSq (vote i) (label i a))))
      hw (fun a => mul_le_mul_of_nonneg_left (htri _ _ _) (hE a))
    have hR : avg w (fun a => indicator E a * bit b i a *
        (2 * (distSq (ref i) (label i a) + distSq (vote i) (label i a)))) =
        2 * (cost ref i + cost vote i) := by
      rw [← avg_add, ← avg_const_mul]
      apply avg_congr
      intro a
      ring
    rw [avg_mul_const, hR] at hcmp
    have heq : d * (condMean w b E i * distSq (ref i) (vote i)) =
        avg w (fun a => indicator E a * bit b i a) * distSq (ref i) (vote i) := by
      unfold condMean
      change d * ((_ / d) * _) = _
      field_simp [show d ≠ 0 from hd.ne']
    rw [heq]
    linarith [hopt i]
  apply le_of_mul_le_mul_left _ hd
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i, 4 * cost ref i := Finset.sum_le_sum fun i _ => hlocal i
    _ = 4 * (∑ i, cost ref i) := (Finset.mul_sum ..).symm
    _ ≤ 4 * (d * H) := mul_le_mul_of_nonneg_left hH (by norm_num)
    _ = d * (4 * H) := by ring

/-- Unweighted voting discrepancy from a conditional observed loss.
All constants are independent of the number of coordinates. -/
theorem vote_loss_of_conditional_consistency (w : A → ℝ) (b : I → A → Bool)
    (E : A → Prop) [DecidablePred E] (label : I → A → L)
    (ref vote : I → L) (distSq : L → L → ℝ)
    (p : I → ℝ) (p₀ M H : ℝ)
    (hw : ∀ a, 0 ≤ w a) (hw₁ : ∑ a, w a = 1)
    (hd : 0 < avg w (indicator E))
    (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hp₀ : 0 < p₀) (hlow : ∀ i, p₀ ≤ p i)
    (hmean : ∀ i, avg w (bit b i) = p i)
    (hind : ∀ i j, i ≠ j → avg w (fun a => bit b i a * bit b j a) = p i * p j)
    (hM : 0 ≤ M) (hbounded : ∀ i, 0 ≤ distSq (ref i) (vote i) ∧ distSq (ref i) (vote i) ≤ M)
    (htri : ∀ x y z, distSq x z ≤ 2 * (distSq x y + distSq z y))
    (hopt : ∀ i, avg w (fun a => indicator E a * bit b i a *
      distSq (vote i) (label i a)) ≤ avg w (fun a => indicator E a * bit b i a *
      distSq (ref i) (label i a)))
    (hH : (∑ i, avg w (fun a => indicator E a * bit b i a *
      distSq (ref i) (label i a))) ≤ avg w (indicator E) * H) :
    (∑ i, distSq (ref i) (vote i)) ≤
      (4 * H) / (p₀ / 2) + (4 * (1 / avg w (indicator E) - 1) / p₀) * M := by
  have hcond (i : I) : 0 ≤ condMean w b E i := by
    unfold condMean
    apply div_nonneg _ hd.le
    apply avg_nonneg _ _ hw
    intro a
    apply mul_nonneg
    · by_cases h : E a <;> simp [indicator,h]
    · cases h : b i a <;> simp [bit,h]
  exact loss_le_of_few_bad (fun i => condMean w b E i)
    (fun i => distSq (ref i) (vote i)) (p₀ / 2) M (4 * H) _
    (by positivity) hcond hbounded hM
    (weighted_vote_loss w b E label ref vote distSq hw hd htri hopt H hH)
    (card_low_condMean w b E p hw hw₁ hp hmean hind hd p₀ hp₀ hlow)

#print axioms vote_loss_of_conditional_consistency
#print axioms loss_le_of_few_bad
#print axioms weighted_vote_loss
end VotingConsistency
end Green17
