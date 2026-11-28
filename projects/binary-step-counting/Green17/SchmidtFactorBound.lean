module
public import Green17.WeightedEckartYoung

/-! Pointwise bounds and exact coefficient extraction for a Schmidt pair. -/
public section
open scoped BigOperators
namespace Green17

theorem weightedInner_take_component {A K : Type*} [Fintype A] [Fintype K] [DecidableEq K]
    (u : A → ℝ) (v : K → A → ℂ) (c : K → ℂ)
    (h : ∀ i j, finiteWeightedInner u (v i) (v j) = if i = j then 1 else 0) (j : K) :
    finiteWeightedInner u (fun x => ∑ i, c i * v i x) (v j) = c j := by
  rw [finiteWeightedInner_sum_left]
  simp_rw [h]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem norm_finiteWeightedInner_le_of_bounded_of_unit {A : Type*} [Fintype A]
    (w : A → ℝ) (f g : A → ℂ) (B : ℝ)
    (hw : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1) (hB : 0 ≤ B)
    (hf : ∀ a, ‖f a‖ ≤ B) (hg : ∑ a, w a * ‖g a‖^2 = 1) :
    ‖finiteWeightedInner w f g‖ ≤ B := by
  have hF : ∑ a, w a * ‖f a‖^2 ≤ B^2 := by
    calc
      _ ≤ ∑ a, w a * B^2 := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf a) 2) (hw a)
      _ = _ := by rw [← Finset.sum_mul,h1,one_mul]
  have H := norm_square_weighted_gram_le Finset.univ w f g (fun a _ => hw a)
  rw [hg,mul_one] at H
  exact le_of_pow_le_pow_left₀ two_ne_zero hB (H.trans hF)

theorem schmidt_exact_row_component {A B K : Type*} [Fintype B] [Fintype K] [DecidableEq K]
    (v : B → ℝ) (F : A → B → ℂ) (a : K → A → ℂ) (b : K → B → ℂ) (c : K → ℝ)
    (hb : ∀ i j, finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0)
    (hF : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y)) (j : K) (x : A) :
    finiteWeightedInner v (F x) (b j) = (c j : ℂ) * a j x := by
  have h : F x = fun y => ∑ i, ((c i : ℂ)*a i x)*b i y := by
    funext y
    simpa only [mul_assoc] using hF x y
  rw [h]
  exact weightedInner_take_component v b _ hb j

theorem schmidt_exact_column_component {A B K : Type*} [Fintype A] [Fintype K] [DecidableEq K]
    (u : A → ℝ) (F : A → B → ℂ) (a : K → A → ℂ) (b : K → B → ℂ) (c : K → ℝ)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0)
    (hF : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y)) (j : K) (y : B) :
    finiteWeightedInner u (fun x => F x y) (a j) = (c j : ℂ) * b j y := by
  have h : (fun x => F x y) = fun x => ∑ i, ((c i : ℂ)*b i y)*a i x := by
    funext x
    rw [hF]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  exact weightedInner_take_component u a _ ha j

/-- Weighted version of BKLM VI Lemma 5.5, with the exact B/c bound. -/
theorem schmidt_factor_sup_bound {A B K : Type*} [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
    (u : A → ℝ) (v : B → ℝ) (F : A → B → ℂ) (a : K → A → ℂ) (b : K → B → ℂ) (c : K → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y)
    (hu₁ : ∑ x, u x = 1) (hv₁ : ∑ y, v y = 1)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0)
    (hF : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y))
    (j : K) (hc : 0 < c j) (M : ℝ) (hM : 0 ≤ M) (hBound : ∀ x y, ‖F x y‖ ≤ M) :
    (∀ x, ‖a j x‖ ≤ M/c j) ∧ ∀ y, ‖b j y‖ ≤ M/c j := by
  have hnormA : (∑ x, u x * ‖a j x‖^2) = 1 := by
    have h := ha j j
    simp only [ite_true,finiteWeightedInner_self] at h
    exact_mod_cast h
  have hnormB : (∑ y, v y * ‖b j y‖^2) = 1 := by
    have h := hb j j
    simp only [ite_true,finiteWeightedInner_self] at h
    exact_mod_cast h
  constructor
  · intro x
    have H := norm_finiteWeightedInner_le_of_bounded_of_unit v (F x) (b j) M hv hv₁ hM (fun y => hBound x y) hnormB
    rw [schmidt_exact_row_component v F a b c hb hF j x, norm_mul, Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hc.le] at H
    apply (le_div_iff₀ hc).2
    simpa only [mul_comm (‖a j x‖)] using H
  · intro y
    have H := norm_finiteWeightedInner_le_of_bounded_of_unit u (fun x => F x y) (a j)
      M hu hu₁ hM (fun x => hBound x y) hnormA
    rw [schmidt_exact_column_component u F a b c ha hF j y, norm_mul, Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hc.le] at H
    apply (le_div_iff₀ hc).2
    simpa only [mul_comm (‖b j y‖)] using H

end Green17
