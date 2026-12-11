module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.SymmDiff

/-! Finite algebra for the swap norm used in Bhangale–Khot–Liu–Minzer VI.
Definitions expose its orbit-average Gram form. -/
public section
open scoped BigOperators
namespace Green17
open Complex

/-- Patching a pair of words by interchanging their coordinates in a mask. -/
@[expose] def exchange {I S : Type*} [DecidableEq I] (mask : Finset I) (x y : I → S) : I → S :=
  fun i => if i ∈ mask then y i else x i

/-- Interchange the coordinates in a mask in both half-words. -/
@[expose] def exchangePair {I S : Type*} [DecidableEq I] (mask : Finset I) (p : (I → S) × (I → S)) :
    (I → S) × (I → S) :=
  (exchange mask p.1 p.2, exchange mask p.2 p.1)

lemma exchangePair_involutive {I S : Type*} [DecidableEq I] (mask : Finset I) :
    Function.Involutive (exchangePair (S := S) mask) := by
  intro p
  apply Prod.ext <;> funext i <;> by_cases hi : i ∈ mask <;> simp [exchangePair, exchange, hi]

lemma exchangePair_comp {I S : Type*} [DecidableEq I] (s t : Finset I) (p : (I → S) × (I → S)) :
    exchangePair s (exchangePair t p) = exchangePair (s \ t ∪ t \ s) p := by
  apply Prod.ext <;> funext i <;> by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp [exchangePair, exchange, hs, ht]

/-- The complex conjugate of the second weighted finite test is implicit in
the swap-norm Gram form; the masses are nonnegative. -/
theorem norm_square_weighted_gram_le {I : Type*} (s : Finset I) (w : I → ℝ)
    (f g : I → ℂ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ‖∑ i ∈ s, (w i : ℂ) * (f i * star (g i))‖ ^ 2 ≤
      (∑ i ∈ s, w i * ‖f i‖ ^ 2) * (∑ i ∈ s, w i * ‖g i‖ ^ 2) := by
  let a := fun i => √(w i) * ‖f i‖
  let b := fun i => √(w i) * ‖g i‖
  have h0 : 0 ≤ ∑ i ∈ s, a i * b i :=
    Finset.sum_nonneg fun i _ => mul_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hx : ‖∑ i ∈ s, (w i : ℂ) * (f i * star (g i))‖ ≤ ∑ i ∈ s, a i * b i := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro i hi
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i hi),
      norm_star, a, b]
    nth_rw 1 [← Real.sq_sqrt (hw i hi)]
    ring
  have ha : (∑ i ∈ s, (a i)^2) = ∑ i ∈ s, w i * ‖f i‖^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [a, mul_pow, Real.sq_sqrt (hw i hi)]
  have hb : (∑ i ∈ s, (b i)^2) = ∑ i ∈ s, w i * ‖g i‖^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [b, mul_pow, Real.sq_sqrt (hw i hi)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
  rw [ha, hb] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans hcs

open scoped symmDiff

/-- The mask average on pairs of words. The normalization is the number of
masks, not the number of pairs. -/
@[expose] noncomputable def swapAverage {I S : Type*} [Fintype I] [DecidableEq I]
    (f : ((I → S) × (I → S)) → ℂ) (p : (I → S) × (I → S)) : ℂ :=
  (∑ s : Finset I, f (exchangePair s p)) / (Fintype.card (Finset I) : ℂ)

theorem swapAverage_exchangePair {I S : Type*} [Fintype I] [DecidableEq I]
    (f : ((I → S) × (I → S)) → ℂ) (s : Finset I) (p : (I → S) × (I → S)) :
    swapAverage f (exchangePair s p) = swapAverage f p := by
  unfold swapAverage
  congr 1
  let e : Finset I ≃ Finset I := (symmDiff_left_involutive s).toPerm _
  apply Fintype.sum_equiv e
  intro t
  change f (exchangePair t (exchangePair s p)) = f (exchangePair (t ∆ s) p)
  rw [exchangePair_comp, Finset.symmDiff_def]

/-- Averaging one factor against an already averaged factor is the same
as averaging both. This is the swap Gram identity before the CS step. -/
theorem swap_inner_eq_gram {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : ((I → S) × (I → S)) → ℝ)
    (f g : ((I → S) × (I → S)) → ℂ)
    (hw : ∀ s p, w (exchangePair s p) = w p) :
    (∑ p, (w p : ℂ) * (f p * star (swapAverage g p))) =
      ∑ p, (w p : ℂ) * (swapAverage f p * star (swapAverage g p)) := by
  classical
  let J := (I → S) × (I → S)
  have hstep (s : Finset I) :
      (∑ p : J, (w p : ℂ) * (f (exchangePair s p) * star (swapAverage g p))) =
      ∑ p : J, (w p : ℂ) * (f p * star (swapAverage g p)) := by
    let e : J ≃ J := (exchangePair_involutive s).toPerm _
    apply Fintype.sum_equiv e
    intro p
    change (w p : ℂ) * (f (exchangePair s p) * star (swapAverage g p)) =
      (w (exchangePair s p) : ℂ) * (f (exchangePair s p) * star (swapAverage g (exchangePair s p)))
    rw [hw, swapAverage_exchangePair]
  let N : ℂ := Fintype.card (Finset I)
  have hN : N ≠ 0 := by
    dsimp [N]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Finset I) ≠ 0)
  symm
  calc
    _ = (∑ p : J, ∑ s : Finset I,
           (w p : ℂ) * (f (exchangePair s p) * star (swapAverage g p))) / N := by
      rw [div_eq_mul_inv]
      -- Fold the conjugate factor back before distributing the first average.
      change (∑ p : J, (w p : ℂ) *
          (((∑ s : Finset I, f (exchangePair s p)) * N⁻¹) * star (swapAverage g p))) = _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      calc
        _ = ((∑ s : Finset I, f (exchangePair s p)) *
            ((w p : ℂ) * star (swapAverage g p))) * N⁻¹ := by ring
        _ = (∑ s : Finset I, (w p : ℂ) *
            (f (exchangePair s p) * star (swapAverage g p))) * N⁻¹ := by
          congr 1
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro s _
          ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [hstep]
      (simp [N, nsmul_eq_mul]; rfl)

/-- The finite swap Cauchy–Schwarz inequality of BKLM VI, Lemma 3.5 (2),
written for pair tests rather than prematurely restricting to rank-one tests. -/
theorem swap_inner_cauchy_schwarz {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : ((I → S) × (I → S)) → ℝ)
    (f g : ((I → S) × (I → S)) → ℂ)
    (hw : ∀ s p, w (exchangePair s p) = w p) (h0 : ∀ p, 0 ≤ w p) :
    ‖∑ p, (w p : ℂ) * (f p * star (swapAverage g p))‖ ^ 2 ≤
      (∑ p, w p * ‖swapAverage f p‖ ^ 2) *
      (∑ p, w p * ‖swapAverage g p‖ ^ 2) := by
  rw [swap_inner_eq_gram w f g hw]
  exact norm_square_weighted_gram_le _ w _ _ (fun p _ => h0 p)

/-- The product law of two independent draws is invariant under coordinate swaps. -/
theorem prod_pair_weight_exchange_invariant {I S : Type*}
    [Fintype I] [DecidableEq I] (w : I → S → ℝ)
    (s : Finset I) (p : (I → S) × (I → S)) :
    (∏ i, w i ((exchangePair s p).1 i) * w i ((exchangePair s p).2 i)) =
      ∏ i, w i (p.1 i) * w i (p.2 i) := by
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [exchangePair, exchange, hi, mul_comm]

end Green17
