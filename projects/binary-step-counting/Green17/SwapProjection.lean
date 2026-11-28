module
public import Green17.SwapJoint

/-! The finite mask average is an orthogonal contraction, and the
all-coordinate exchange can be averaged first. -/
public section
open scoped BigOperators
namespace Green17

theorem swapAverage_contracts_sq {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : ((I → S) × (I → S)) → ℝ) (f : ((I → S) × (I → S)) → ℂ)
    (hw : ∀ m p, w (exchangePair m p) = w p) (hw₀ : ∀ p, 0 ≤ w p) :
    (∑ p, w p * ‖swapAverage f p‖ ^ 2) ≤ ∑ p, w p * ‖f p‖ ^ 2 := by
  let P := ∑ p, w p * ‖swapAverage f p‖ ^ 2
  let Q := ∑ p, w p * ‖f p‖ ^ 2
  have hp : 0 ≤ P :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hw₀ p) (sq_nonneg _)
  have hq : 0 ≤ Q :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hw₀ p) (sq_nonneg _)
  have h := norm_square_weighted_gram_le Finset.univ w f (swapAverage f) (fun p _ => hw₀ p)
  rw [swap_inner_eq_gram w f f hw] at h
  have hr : (∑ p, (w p : ℂ) * (swapAverage f p * star (swapAverage f p))) = (P : ℂ) := by
    simp only [P, Complex.ofReal_sum, Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
    ring
  rw [hr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp] at h
  change P ^ 2 ≤ Q * P at h
  change P ≤ Q
  rcases hp.eq_or_lt with hzero | hpos
  · exact hzero.symm.trans_le hq
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using h) hpos

theorem exchangePair_univ {I S : Type*} [Fintype I] [DecidableEq I]
    (p : (I → S) × (I → S)) : exchangePair Finset.univ p = p.swap := by
  apply Prod.ext <;> funext i <;> simp [exchangePair, exchange]

theorem swapAverage_precompose_exchangePair {I S : Type*} [Fintype I] [DecidableEq I]
    (f : ((I → S) × (I → S)) → ℂ) (s : Finset I) (p : (I → S) × (I → S)) :
    swapAverage (fun q => f (exchangePair s q)) p = swapAverage f p := by
  rw [← swapAverage_exchangePair f s p]
  unfold swapAverage
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  apply congrArg f
  apply Prod.ext <;> funext i <;> by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp [exchangePair, exchange, hs, ht]

theorem swapAverage_half_symmetrize {I S : Type*} [Fintype I] [DecidableEq I]
    (f : ((I → S) × (I → S)) → ℂ) (p : (I → S) × (I → S)) :
    swapAverage (fun q => (f q + f q.swap) / 2) p = swapAverage f p := by
  have h := swapAverage_precompose_exchangePair f Finset.univ p
  simp only [exchangePair_univ] at h
  have hs : (∑ t : Finset I, f ((exchangePair t p).swap)) =
      ∑ t : Finset I, f (exchangePair t p) := by
    unfold swapAverage at h
    have hn : (Fintype.card (Finset I) : ℂ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Finset I) ≠ 0)
    exact (div_left_inj' hn).mp h
  unfold swapAverage
  simp_rw [div_eq_mul_inv _ (2 : ℂ)]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, hs]
  ring

end Green17
