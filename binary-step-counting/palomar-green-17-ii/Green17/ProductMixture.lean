module
public import Green17.TernarySymmetry

/-! Exact finite product expansion for a local mixture law. -/
public section
open scoped BigOperators
namespace Green17

/-- Expanding a product of two-component laws gives the weighted averages over
all coordinate masks. Each mask fixes which component supplies the local atom. -/
theorem product_mixture_expansion {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (v u w : A → ℝ) (α : ℝ) (hk : ∀ a, w a = α * v a + (1-α) * u a)
    (f : (I → A) → ℂ) :
    (∑ x : I → A, (∏ i, (w (x i) : ℂ)) * f x) =
      ∑ S ∈ (Finset.univ : Finset I).powerset, ∑ x : I → A,
        ((∏ i ∈ S, (α * v (x i) : ℝ)) : ℂ) *
          ((∏ i ∈ (Finset.univ : Finset I) \ S, ((1-α) * u (x i) : ℝ)) : ℂ) * f x := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have hprod :
      (∏ i : I, (w (x i) : ℂ)) =
        ∑ S ∈ (Finset.univ : Finset I).powerset,
          ((∏ i ∈ S, (α * v (x i) : ℝ)) : ℂ) *
            ((∏ i ∈ (Finset.univ : Finset I) \ S, ((1-α) * u (x i) : ℝ)) : ℂ) := by
    push_cast
    simp only [hk, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    exact Finset.prod_add (fun i : I => (α : ℂ) * (v (x i) : ℂ))
      (fun i : I => (1 - (α : ℂ)) * (u (x i) : ℂ)) (Finset.univ : Finset I)
  rw [hprod, Finset.sum_mul]

/-- Dropping a bounded factor in a normalized finite weighted correlation
costs at most the squared norm of the remaining factor. -/
theorem weighted_test_correlation_square_le {A : Type*} [Fintype A]
    (w : A → ℝ) (f g : A → ℂ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (hg : ∀ a, ‖g a‖ ≤ 1) :
    ‖∑ a, (w a : ℂ) * (f a * g a)‖^2 ≤ ∑ a, w a * ‖f a‖^2 := by
  have h := norm_square_weighted_gram_le Finset.univ w f (fun a => star (g a)) (fun a _ => hw0 a)
  simp only [star_star, norm_star] at h
  have hg' : (∑ a, w a * ‖g a‖^2) ≤ 1 := by
    calc
      _ ≤ ∑ a, w a := Finset.sum_le_sum fun a _ => by
        have hh := pow_le_pow_left₀ (norm_nonneg _) (hg a) 2
        simpa using mul_le_mul_of_nonneg_left hh (hw0 a)
      _ = 1 := hw1
  have hf0 : 0 ≤ ∑ a, w a * ‖f a‖^2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw0 a) (sq_nonneg _)
  exact h.trans ((mul_le_mul_of_nonneg_left hg' hf0).trans_eq (mul_one _))

/-- Interchange the two outer symbols of the full labelled atom. -/
@[expose] def symAtomSwap (s : SymmetricPathAtom) : SymmetricPathAtom :=
  (s.2.2.1,s.2.1,s.1,s.2.2.2)

theorem symAtomSwap_involutive : Function.Involutive symAtomSwap := by
  rintro ⟨a,m,b,yz⟩
  rfl

theorem symmetricAtomMass_swap (s : SymmetricPathAtom) :
    symmetricAtomMass (symAtomSwap s) = symmetricAtomMass s := by
  rcases s with ⟨a,m,b,yz⟩
  exact symmetricPathMass_swap b m a yz

/-- A mask swaps outer labels precisely at its active coordinates. -/
@[expose] def swapSymmetricWord {I : Type*} [DecidableEq I] (S : Finset I)
    (x : I → SymmetricPathAtom) (i : I) :=
  if i ∈ S then symAtomSwap (x i) else x i

theorem swapSymmetricWord_involutive {I : Type*} [DecidableEq I] (S : Finset I) :
    Function.Involutive (swapSymmetricWord S) := by
  intro x
  funext i
  by_cases hi : i ∈ S
  · simpa [swapSymmetricWord, hi] using symAtomSwap_involutive (x i)
  · simp [swapSymmetricWord, hi]

/-- Exact invariance of the product experiment under every coordinate-wise
swap, leaving middle labels and retained endpoints fixed. -/
theorem symmetric_product_swap_invariant {I : Type*}
    [Fintype I] [DecidableEq I] (S : Finset I)
    (f : (I → SymmetricPathAtom) → ℂ) :
    (∑ x : I → SymmetricPathAtom,
      (∏ i, (symmetricAtomMass (x i) : ℂ)) * f (swapSymmetricWord S x)) =
        ∑ x : I → SymmetricPathAtom, (∏ i, (symmetricAtomMass (x i) : ℂ)) * f x := by
  let e : (I → SymmetricPathAtom) ≃ (I → SymmetricPathAtom) :=
    (swapSymmetricWord_involutive S).toPerm _
  apply Fintype.sum_equiv e
  intro x
  change (∏ i, (symmetricAtomMass (x i) : ℂ)) * f (swapSymmetricWord S x) =
    (∏ i, (symmetricAtomMass (swapSymmetricWord S x i) : ℂ)) * f (swapSymmetricWord S x)
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [swapSymmetricWord, hi, symmetricAtomMass_swap]

/-- Average over all swaps of the outer labels, keeping joint coordinates
and the middle symbols coupled. -/
@[expose] noncomputable def swapSymmetricAverage {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → SymmetricPathAtom) → ℂ) (x : I → SymmetricPathAtom) : ℂ :=
  (∑ S : Finset I, f (swapSymmetricWord S x)) / (Fintype.card (Finset I) : ℂ)

theorem symmetric_product_swap_correlation_eq {I : Type*} [Fintype I] [DecidableEq I]
    (f g : (I → SymmetricPathAtom) → ℂ)
    (hg : ∀ S x, g (swapSymmetricWord S x) = g x) :
    (∑ x : I → SymmetricPathAtom, (∏ i, (symmetricAtomMass (x i) : ℂ)) * (f x * g x)) =
      ∑ x : I → SymmetricPathAtom,
        (∏ i, (symmetricAtomMass (x i) : ℂ)) * (swapSymmetricAverage f x * g x) := by
  classical
  let W : (I → SymmetricPathAtom) → ℂ := fun x => ∏ i, (symmetricAtomMass (x i) : ℂ)
  let N : ℂ := Fintype.card (Finset I)
  have hN : N ≠ 0 := by
    dsimp [N]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Finset I) ≠ 0)
  have he (S : Finset I) :
      (∑ x, W x * (f (swapSymmetricWord S x) * g x)) =
        ∑ x, W x * (f x * g x) := by
    simpa only [hg S] using
      symmetric_product_swap_invariant S (fun x => f x * g x)
  symm
  calc
    _ = (∑ x, ∑ S : Finset I, W x * (f (swapSymmetricWord S x) * g x)) / N := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      change W x * (((∑ S : Finset I, f (swapSymmetricWord S x)) / N) * g x) = _
      rw [div_eq_mul_inv]
      calc
        _ = ((∑ S : Finset I, f (swapSymmetricWord S x)) * (W x * g x)) * N⁻¹ := by ring
        _ = _ := by
          congr 1
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro S _
          ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [he]
      (simp [N, nsmul_eq_mul]; rfl)

/-- Finite symmetric-law analogue of the averaged restriction bound in
BKLM VI §3.3.2: the middle and retained roles can be dropped after their
outer-swap invariance has been used. -/
theorem symmetric_product_swap_correlation_square_le {I : Type*} [Fintype I] [DecidableEq I]
    (f g : (I → SymmetricPathAtom) → ℂ)
    (hg : ∀ S x, g (swapSymmetricWord S x) = g x) (hg1 : ∀ x, ‖g x‖ ≤ 1) :
    ‖∑ x : I → SymmetricPathAtom, (∏ i, (symmetricAtomMass (x i) : ℂ)) * (f x * g x)‖^2 ≤
      ∑ x : I → SymmetricPathAtom,
        (∏ i, symmetricAtomMass (x i)) * ‖swapSymmetricAverage f x‖^2 := by
  rw [symmetric_product_swap_correlation_eq f g hg]
  let W : (I → SymmetricPathAtom) → ℝ := fun x => ∏ i, symmetricAtomMass (x i)
  have h0 (x : I → SymmetricPathAtom) : 0 ≤ W x :=
    Finset.prod_nonneg fun i _ => symmetricPathMass_nonneg _ _ _ _
  have h1 : (∑ x, W x) = 1 := by
    dsimp [W]
    rw [← Fintype.prod_sum]
    simp [symmetricAtomMass_total]
  simpa only [W, Complex.ofReal_prod] using
    weighted_test_correlation_square_le W (swapSymmetricAverage f) g h0 h1 hg1

end Green17

