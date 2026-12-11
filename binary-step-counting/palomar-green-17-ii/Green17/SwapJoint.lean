module
public import Green17.SwapRestrictionBound

/-! The joint input-output law of the finite swap experiment. -/
public section
open scoped BigOperators
namespace Green17

@[expose] noncomputable def coordinatePairMass {I S : Type*} [Fintype I]
    (w : I → S → ℝ) (p : (I → S) × (I → S)) : ℝ :=
  (∏ i, w i (p.1 i)) * (∏ i, w i (p.2 i))

/-- Integrate over a uniform mask and independently drawn product words. -/
@[expose] noncomputable def swapJointMean {I S A : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    [Field A] (w : ((I → S) × (I → S)) → A)
    (h : ((I → S) × (I → S)) → ((I → S) × (I → S)) → A) : A :=
  (∑ m : Finset I, ∑ p, w p * h p (exchangePair m p)) / (Fintype.card (Finset I) : A)

theorem swapJointMean_first {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : ((I → S) × (I → S)) → ℝ) (H : ((I → S) × (I → S)) → ℝ) :
    swapJointMean w (fun p _ => H p) = ∑ p, w p * H p := by
  unfold swapJointMean
  have hN : (Fintype.card (Finset I) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Finset I) ≠ 0)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hN

theorem coordinatePairMass_exchange {I S : Type*} [Fintype I] [DecidableEq I]
    (w : I → S → ℝ) (m : Finset I) (p : (I → S) × (I → S)) :
    coordinatePairMass w (exchangePair m p) = coordinatePairMass w p := by
  simp only [coordinatePairMass, ← Finset.prod_mul_distrib]
  exact prod_pair_weight_exchange_invariant w m p

theorem swapJointMean_second {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (H : ((I → S) × (I → S)) → ℝ) :
    swapJointMean (coordinatePairMass w) (fun _ p => H p) =
      ∑ p, coordinatePairMass w p * H p := by
  have h (m : Finset I) :
      (∑ p, coordinatePairMass w p * H (exchangePair m p)) =
      ∑ p, coordinatePairMass w p * H p := by
    apply Fintype.sum_equiv ((exchangePair_involutive (S := S) m).toPerm _)
    intro p
    change coordinatePairMass w p * H (exchangePair m p) =
      coordinatePairMass w (exchangePair m p) * H (exchangePair m p)
    rw [coordinatePairMass_exchange]
  have hfirst := swapJointMean_first (coordinatePairMass w) H
  unfold swapJointMean at hfirst ⊢
  simp_rw [h]
  exact hfirst



/-- Finite mass of a specific pair of an input pair and an output pair. -/
@[expose] noncomputable def swapJointWeight {I S A : Type*} [Fintype I] [DecidableEq I]
    [Field A] (w : ((I → S) × (I → S)) → A)
    (p : ((I → S) × (I → S)) × ((I → S) × (I → S))) : A := by
  classical
  exact (∑ m : Finset I, if p.2 = exchangePair m p.1 then w p.1 else 0) /
    (Fintype.card (Finset I) : A)

theorem swapJointWeight_nonneg {I S : Type*} [Fintype I] [DecidableEq I]
    (w : ((I → S) × (I → S)) → ℝ) (hw : ∀ p, 0 ≤ w p) (p) :
    0 ≤ swapJointWeight w p := by
  classical
  unfold swapJointWeight
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun m _ => by split <;> simp [hw]

theorem swapJointMean_eq_mass_sum {I S A : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [Field A] (w : ((I → S) × (I → S)) → A)
    (H : ((I → S) × (I → S)) → ((I → S) × (I → S)) → A) :
    swapJointMean w H = ∑ p, swapJointWeight w p * H p.1 p.2 := by
  classical
  let N : A := Fintype.card (Finset I)
  calc
    _ = (∑ m : Finset I, ∑ p, ∑ q,
        (if q = exchangePair m p then w p else 0) * H p q) / N := by
      unfold swapJointMean
      congr 1
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro p _
      simp [ite_mul]
    _ = (∑ p, ∑ q, ∑ m : Finset I,
        (if q = exchangePair m p then w p else 0) * H p q) / N := by
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = _ := by
      unfold swapJointWeight
      conv_rhs => rw [Fintype.sum_prod_type]
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q _
      rw [← Finset.sum_mul, div_eq_mul_inv]
      ring

theorem swapJointWeight_complex {I S : Type*} [Fintype I] [DecidableEq I]
    (w : ((I → S) × (I → S)) → ℝ) (p) :
    swapJointWeight (fun x => (w x : ℂ)) p = ((swapJointWeight (A := ℝ) w p : ℝ) : ℂ) := by
  classical
  simp only [swapJointWeight, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  congr 1
  exact Finset.sum_congr rfl fun m _ => by split <;> simp_all

end Green17
