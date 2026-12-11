module
public import Green17.SwapCoordinates
public import Green17.WeightedOrthogonality

/-! Pointwise factorization of the averaging projector. -/
public section
open scoped BigOperators
namespace Green17

theorem swapAverage_sum_coordinates {I J S : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (G : ((I → S) × (I → S)) → ((J → S) × (J → S)) → ℂ)
    (p : ((I ⊕ J) → S) × ((I ⊕ J) → S)) :
    swapAverage (fun q => G (sumWordPairs I J S q).1 (sumWordPairs I J S q).2) p =
      swapAverage (fun q => swapAverage (G q) (sumWordPairs I J S p).2) (sumWordPairs I J S p).1 := by
  let a : ℂ := Fintype.card (Finset I)
  let b : ℂ := Fintype.card (Finset J)
  let H (m : Finset I) (n : Finset J) :=
    G (exchangePair m (sumWordPairs I J S p).1) (exchangePair n (sumWordPairs I J S p).2)
  calc
    _ = (∑ m : Finset I, ∑ n : Finset J, H m n) / (a*b) := by
      unfold swapAverage
      rw [card_sum_masks, Nat.cast_mul]
      congr 1
      rw [← Fintype.sum_prod_type (fun mn : Finset I × Finset J => H mn.1 mn.2)]
      apply Fintype.sum_equiv Finset.sumEquiv.toEquiv
      intro m
      dsimp only
      rw [sumWordPairs_exchange]
      rfl
    _ = _ := by
      unfold swapAverage
      change _ = (∑ m : Finset I, (∑ n : Finset J, H m n) / b) / a
      rw [mul_comm a b, ← div_div]
      simp only [div_eq_mul_inv, Finset.sum_mul]

/-- A mask average fixes symmetric functions on one-coordinate pairs. -/
theorem swapAverage_singleton_of_symmetric {I S : Type*} [Fintype I] [DecidableEq I]
    [Subsingleton I]
    (G : ((I → S) × (I → S)) → ℂ) (hG : ∀ p, G p.swap = G p)
    (p : (I → S) × (I → S)) :
    swapAverage G p = G p := by
  unfold swapAverage
  have hm (m : Finset I) : G (exchangePair m p) = G p := by
    rcases m.eq_empty_or_nonempty with he | hn
    · subst m
      apply congrArg G
      apply Prod.ext <;> funext i <;> simp [exchangePair, exchange]
    · obtain ⟨i,hi⟩ := hn
      have hu : m = Finset.univ := by
        ext j
        have hj : j = i := Subsingleton.elim _ _
        simp [hj, hi]
      rw [hu, exchangePair_univ, hG]
  simp only [hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : (Fintype.card (Finset I) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Finset I) ≠ 0)
  exact mul_div_cancel_left₀ _ hN

theorem swapAverage_sum_mul {I S K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
    (c : K → ℂ) (G : K → ((I → S) × (I → S)) → ℂ) (p : (I → S) × (I → S)) :
    swapAverage (fun q => ∑ k, c k * G k q) p = ∑ k, c k * swapAverage (G k) p := by
  unfold swapAverage
  rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
  simp only [← Finset.mul_sum, div_eq_mul_inv, mul_assoc]


theorem swapAverage_rank_flip {I S : Type*} [Fintype I] [DecidableEq I]
    (f g : (I → S) → ℂ) (p : (I → S) × (I → S)) :
    swapAverage (fun q => g q.1 * f q.2) p = swapAverage (fun q => f q.1 * g q.2) p := by
  have h := swapAverage_precompose_exchangePair (fun q => f q.1 * g q.2) Finset.univ p
  simp only [exchangePair_univ, Prod.fst_swap, Prod.snd_swap, mul_comm] at h ⊢
  exact h

/-- When the right projected pair is symmetric under flipping spectral
indices, the additional one-coordinate swap leaves the expansion unchanged. -/
theorem singleton_spectral_average {I S K : Type*} [Fintype I] [DecidableEq I]
    [Subsingleton I] [Fintype K]
    (a : K → (I → S) → ℂ) (c : K × K → ℂ)
    (hc : ∀ k, c k.swap = c k) (p : (I → S) × (I → S)) :
    swapAverage (fun q => ∑ k : K × K, c k * (a k.1 q.1 * a k.2 q.2)) p =
      ∑ k : K × K, c k * (a k.1 p.1 * a k.2 p.2) := by
  apply swapAverage_singleton_of_symmetric
  intro q
  apply Fintype.sum_equiv (Equiv.prodComm K K)
  intro k
  have h := hc k
  simp only [Prod.fst_swap, Prod.snd_swap, Equiv.prodComm_apply] at h ⊢
  rw [h]
  ring

end Green17
