module
public import Green17.OrthogonalSwap

/-! The diagonal/off-diagonal spectral weight bookkeeping for the near-unit
swap inverse. -/
public section
open scoped BigOperators
namespace Green17

/-- If a quadratic spectral mixture has at most unit diagonal entries and
off-diagonal entries at most one half, large average forces a large weight. -/
theorem normalized_swap_spectral_mixture_le {J : Type*} [Fintype J] [DecidableEq J]
    (w : J → ℝ) (E : J → J → ℝ) (c : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hn : ∑ j, w j = 1) (hc : ∀ j, w j ≤ c)
    (hd : ∀ j, E j j ≤ 1) (ho : ∀ j k, j ≠ k → E j k ≤ 1/2) :
    (∑ j, ∑ k, w j * w k * E j k) ≤ (1+c)/2 := by
  have hl (j k : J) : w j * w k * E j k ≤
      w j * w k / 2 + if j = k then w j ^ 2 / 2 else 0 := by
    by_cases h : j = k
    · subst k
      simp only [ite_true]
      have H := mul_le_mul_of_nonneg_left (hd j) (mul_nonneg (hw j) (hw j))
      linarith
    · simp only [h, ite_false, add_zero]
      have H := mul_le_mul_of_nonneg_left (ho j k h) (mul_nonneg (hw j) (hw k))
      linarith
  calc
    _ ≤ ∑ j, ∑ k, (w j * w k / 2 + if j = k then w j ^ 2 / 2 else 0) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hl j k
    _ = ∑ j, (w j / 2 + w j ^ 2 / 2) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_add_distrib]
      have H : (∑ k, w j * w k / 2) = w j / 2 := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, hn, mul_one]
      rw [H]
      simp
    _ ≤ ∑ j, (w j / 2 + c * w j / 2) := by
      apply Finset.sum_le_sum
      intro j _
      have H : w j ^ 2 ≤ c * w j := by
        simpa only [pow_two] using (mul_le_mul_of_nonneg_right (hc j) (hw j))
      linarith
    _ = _ := by
      simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, hn, mul_one]
      ring

/-- Consequently a unit normalized spectrum has a coefficient at least
`1 - 2ε` whenever its swap mixture is at least `1 - ε`. -/
theorem normalized_swap_spectral_leading_weight {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (w : J → ℝ) (E : J → J → ℝ) (ε : ℝ) (hw : ∀ j, 0 ≤ w j)
    (hn : ∑ j, w j = 1) (hd : ∀ j, E j j ≤ 1) (ho : ∀ j k, j ≠ k → E j k ≤ 1/2)
    (h : 1-ε ≤ ∑ j, ∑ k, w j * w k * E j k) :
    ∃ j, 1-2*ε ≤ w j := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  have H := normalized_swap_spectral_mixture_le w E (w j) hw hn
    (fun k => hj k (Finset.mem_univ k)) hd ho
  exact ⟨j, by linarith⟩


/-- Isolate the leading diagonal of the normalized spectral mixture. -/
theorem spectral_mixture_single_le {J : Type*} [Fintype J] [DecidableEq J]
    (w : J → ℝ) (E : J → J → ℝ) (r : J)
    (hw : ∀ j, 0 ≤ w j) (hn : ∑ j, w j = 1) (he : ∀ j k, E j k ≤ 1)
    (ho : ∀ j k, j ≠ k → E j k ≤ 1/2) :
    (∑ j, ∑ k, w j * w k * E j k) ≤ w r ^ 2 * E r r + (1 - w r) := by
  let U (j : J) := if j = r then w j else 0
  let V (j : J) := if j = r then 0 else w j
  have hU : (∑ j, U j) = w r := by simp [U]
  have hV : (∑ j, V j) = 1 - w r := by
    have hv (j : J) : U j + V j = w j := by by_cases h : j = r <;> simp [U,V,h]
    have h := Finset.sum_congr (rfl : (Finset.univ : Finset J) = Finset.univ) (fun j _ => hv j)
    rw [Finset.sum_add_distrib, hU, hn] at h
    linarith
  let B (j k : J) := U j * U k * E r r + (U j * V k + V j * U k)/2 + V j * V k
  have hpoint (j k : J) : w j * w k * E j k ≤ B j k := by
    by_cases hj : j = r <;> by_cases hk : k = r
    · simp [B,U,V,hj,hk]
    · have H := mul_le_mul_of_nonneg_left (ho j k (by intro h; exact hk (h ▸ hj)))
        (mul_nonneg (hw j) (hw k))
      simp only [B,U,V,hj,hk,ite_true,ite_false,zero_mul,mul_zero,zero_add,add_zero] at *
      linarith
    · have H := mul_le_mul_of_nonneg_left (ho j k (by intro h; exact hj (h.symm ▸ hk)))
        (mul_nonneg (hw j) (hw k))
      simp only [B,U,V,hj,hk,ite_true,ite_false,zero_mul,mul_zero,zero_add,add_zero] at *
      linarith
    · simpa [B,U,V,hj,hk] using mul_le_mul_of_nonneg_left (he j k) (mul_nonneg (hw j) (hw k))
  have hsum : (∑ j, ∑ k, B j k) = w r ^ 2 * E r r + (1-w r) := by
    have H (j : J) : (∑ k, B j k) =
        U j * w r * E r r + (U j * (1-w r) + V j * w r)/2 + V j * (1-w r) := by
      simp only [B, div_eq_mul_inv, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hU, hV]
    simp_rw [H]
    simp only [div_eq_mul_inv, Finset.sum_add_distrib, ← Finset.sum_mul, hU, hV]
    ring
  exact (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hpoint j k).trans_eq hsum

/-- For the near-unit regime, the leading Schmidt row improves the swap
score by at least half the mass removed. -/
theorem leading_swap_gain {q p q₁ : ℝ}
    (hq : (19:ℝ)/20 ≤ q) (hp : 9/10 ≤ p) (hp₁ : p ≤ 1)
    (h : q ≤ p^2*q₁ + (1-p)) : q + (1-p)/2 ≤ q₁ := by
  have hp0 : 0 ≤ p := by linarith
  have hpSq : p^2 ≤ 1 := by nlinarith
  have hδ : 0 ≤ 1-p := sub_nonneg.mpr hp₁
  have hmul : (1/2 : ℝ) ≤ (1+p)*q-1 := by
    have H := mul_le_mul (show (19:ℝ)/10 ≤ 1+p by linarith) hq (by norm_num) (by linarith)
    nlinarith
  have hprod := mul_le_mul_of_nonneg_left hmul hδ
  have ha : (1-p)/2 ≤ p^2*(q₁-q) := by nlinarith
  have hdiff : 0 ≤ q₁-q := by
    by_contra! hh
    have H := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg p) hh.le
    have H' : 0 < p^2 := sq_pos_of_pos (by linarith)
    have H'' := mul_neg_of_pos_of_neg H' hh
    linarith
  have hb := mul_le_mul_of_nonneg_right hpSq hdiff
  nlinarith

end Green17
