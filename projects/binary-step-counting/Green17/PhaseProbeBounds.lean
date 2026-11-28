module
public import Green17.SchmidtCombinedProbe

/-! Exact normalization and pointwise bounds on the finite phase probes. -/
public section
open scoped BigOperators
namespace Green17

theorem weighted_linear_combination_bound {A K : Type*} [Fintype K]
    (a : K → A → ℂ) (c : K → ℂ) (M : ℝ) (hM : ∀ k x, ‖c k‖*‖a k x‖ ≤ M)
    (x : A) :
    ‖∑ i, c i*a i x‖ ≤ (Fintype.card K : ℝ)*M := by
  calc
    _ ≤ ∑ i, ‖c i*a i x‖ := norm_sum_le _ _
    _ ≤ ∑ _ : K, M := Finset.sum_le_sum fun i _ => by
      simpa only [norm_mul] using hM i x
    _ = _ := by simp [nsmul_eq_mul]

/-- The retained right phase sum is unit-bounded in energy and is
pointwise bounded by the retained number of coefficients times M. -/
theorem retained_phase_right_bounds {A K : Type*} [Fintype A] [Fintype K] [DecidableEq K]
    (w : A → ℝ) (b : K → A → ℂ) (c : K → ℝ) (β : K → ℂ) (M : ℝ)
    (hb : ∀ i j, finiteWeightedInner w (b i) (b j) = if i=j then 1 else 0)
    (hc : ∀ i, 0 < c i) (hβ : ∀ i, ‖β i‖ = 1) (hc₁ : ∑ i, c i^2 ≤ 1)
    (hM : ∀ i x, ‖b i x‖ ≤ M/c i) :
    let H (x : A) := ∑ i, ((c i:ℂ)*β i)*b i x
    (∑ x, w x * ‖H x‖^2) ≤ 1 ∧ ∀ x, ‖H x‖ ≤ (Fintype.card K:ℝ)*M := by
  dsimp only
  constructor
  · rw [weighted_orthonormal_sum_norm_sq _ _ _ hb]
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,hβ,mul_one,sq_abs] using hc₁
  · intro x
    apply weighted_linear_combination_bound _ _ M _ x
    intro i y
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hc i).le,hβ,mul_one]
    exact (mul_le_mul_of_nonneg_left (hM i y) (hc i).le).trans_eq
      (mul_div_cancel₀ M (hc i).ne')

/-- The left phase probe has exact unit energy and an explicit uniform bound. -/
theorem retained_phase_left_bounds {A K : Type*} [Fintype A] [Fintype K] [DecidableEq K]
    [Nonempty K] (w : A → ℝ) (a : K → A → ℂ) (β : K → ℂ) (L : ℝ)
    (ha : ∀ i j, finiteWeightedInner w (a i) (a j) = if i=j then 1 else 0)
    (hβ : ∀ i, ‖β i‖ = 1) (_hL : 0 ≤ L) (hBound : ∀ i x, ‖a i x‖ ≤ L) :
    let n := (Fintype.card K : ℝ)
    let G (x : A) := ∑ i, (((√n)⁻¹ : ℝ):ℂ)*star (β i)*a i x
    (∑ x, w x*‖G x‖^2) = 1 ∧ ∀ x, ‖G x‖ ≤ (Fintype.card K:ℝ)*L := by
  dsimp only
  let n := (Fintype.card K : ℝ)
  let d (i : K) := (((√n)⁻¹ : ℝ):ℂ)*star (β i)
  have hn : 0 < n := by
    dsimp only [n]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hn₁ : 1 ≤ n := by
    dsimp only [n]
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card K))
  have hs : 0 < √n := Real.sqrt_pos.mpr hn
  have hd (i : K) : ‖d i‖ = (√n)⁻¹ := by
    simp only [d,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hs.le),norm_star,hβ,mul_one]
  constructor
  · change (∑ x, w x * ‖∑ i, d i*a i x‖^2) = _
    rw [weighted_orthonormal_sum_norm_sq _ _ _ ha]
    simp only [hd,inv_pow,Real.sq_sqrt hn.le,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,n,mul_inv_cancel₀ hn.ne']
  · intro x
    change ‖∑ i, d i*a i x‖ ≤ _
    apply weighted_linear_combination_bound _ _ L _ x
    intro i y
    rw [hd]
    have H : 1 ≤ √n := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn₁
    exact (mul_le_mul (inv_le_one_of_one_le₀ H) (hBound i y) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

end Green17
