module
public import Green17.SwapNorm

/-! Weighted rectangular Gram estimates, the algebra behind the box inequalities. -/
public section
open scoped BigOperators
namespace Green17

/-- The row or column Gram kernel for a weighted rectangular array. -/
@[expose] noncomputable def rectGram {X Y : Type*} [Fintype Y]
    (v : Y → ℝ) (f g : X → Y → ℂ) (x x' : X) : ℂ :=
  ∑ y, (v y : ℂ) * (f x y * star (g x' y))

/-- The mixed box energy. It is nonnegative even before the weights
are normalized to probability masses. -/
@[expose] noncomputable def rectEnergy {X Y : Type*} [Fintype X] [Fintype Y]
    (u : X → ℝ) (v : Y → ℝ) (f g : X → Y → ℂ) : ℝ :=
  ∑ x, ∑ x', u x * u x' * ‖rectGram v f g x x'‖ ^ 2

/-- The mixed box energy, viewed by expanding squares and summing
over the other coordinate first. -/
theorem rectEnergy_cast_eq_column {X Y : Type*} [Fintype X] [Fintype Y]
    (u : X → ℝ) (v : Y → ℝ) (f g : X → Y → ℂ) :
    (rectEnergy u v f g : ℂ) =
      ∑ y, ∑ y', ((v y * v y' : ℝ) : ℂ) *
        (rectGram u (Function.swap f) (Function.swap f) y y' *
          star (rectGram u (Function.swap g) (Function.swap g) y y')) := by
  classical
  let T (x x' : X) (y y' : Y) :=
    ((u x : ℂ) * (u x' : ℂ) * (v y : ℂ) * (v y' : ℂ)) *
      (f x y * star (f x y') * star (g x' y) * g x' y')
  have hstar (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  have hsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    exact mul_comm _ _
  calc
    _ = ∑ x, ∑ x', ∑ y, ∑ y', T x x' y y' := by
      simp only [rectEnergy, Complex.ofReal_sum, Complex.ofReal_mul]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro x' _
      simp only [hsq, rectGram, star_sum, star_mul, star_star, hstar,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro y' _
      dsimp [T]
      ring
    _ = ∑ y, ∑ y', ∑ x, ∑ x', T x x' y y' := by
      calc
        _ = ∑ x, ∑ y, ∑ x', ∑ y', T x x' y y' := by
          exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ y, ∑ x, ∑ x', ∑ y', T x x' y y' := Finset.sum_comm
        _ = ∑ y, ∑ x, ∑ y', ∑ x', T x x' y y' := by
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro y' _
      simp only [rectGram, Function.swap, star_sum, star_mul, hstar, star_star,
        Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro x' _
      dsimp [T]
      ring


theorem rectEnergy_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (u : X → ℝ) (v : Y → ℝ) (f g : X → Y → ℂ) (hu : ∀ x, 0 ≤ u x) :
    0 ≤ rectEnergy u v f g :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun x' _ =>
    mul_nonneg (mul_nonneg (hu x) (hu x')) (sq_nonneg _)

/-- Mixed box energy is bounded by the geometric mean of the two pure boxes. -/
theorem rectEnergy_mixed_sq_le {X Y : Type*} [Fintype X] [Fintype Y]
    (u : X → ℝ) (v : Y → ℝ) (f g : X → Y → ℂ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    rectEnergy u v f g ^ 2 ≤ rectEnergy u v f f * rectEnergy u v g g := by
  let w (p : Y × Y) := v p.1 * v p.2
  let F (p : Y × Y) := rectGram u (Function.swap f) (Function.swap f) p.1 p.2
  let G (p : Y × Y) := rectGram u (Function.swap g) (Function.swap g) p.1 p.2
  have hg := norm_square_weighted_gram_le (Finset.univ : Finset (Y × Y)) w F G
    (fun p _ => mul_nonneg (hv p.1) (hv p.2))
  have H (a b : X → Y → ℂ) :
      (rectEnergy u v a b : ℂ) =
      ∑ p : Y × Y, (w p : ℂ) *
        (rectGram u (Function.swap a) (Function.swap a) p.1 p.2 *
          star (rectGram u (Function.swap b) (Function.swap b) p.1 p.2)) := by
    rw [Fintype.sum_prod_type]
    exact rectEnergy_cast_eq_column u v a b
  have Hdiag (a : X → Y → ℂ) :
      rectEnergy u v a a =
        ∑ p : Y × Y, w p * ‖rectGram u (Function.swap a) (Function.swap a) p.1 p.2‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [H]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, starRingEnd_apply]; ring
  change ‖∑ p : Y × Y, (w p : ℂ) * (F p * star (G p))‖ ^ 2 ≤
      (∑ p : Y × Y, w p * ‖F p‖ ^ 2) * (∑ p : Y × Y, w p * ‖G p‖ ^ 2) at hg
  rw [← H f g] at hg
  simpa only [F, G, ← Hdiag, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (rectEnergy_nonneg u v f g hu)] using hg


/-- Four-function box form on a product of two finite spaces. -/
@[expose] noncomputable def rectBox {X Y : Type*} [Fintype X] [Fintype Y]
    (u : X → ℝ) (v : Y → ℝ) (f₁ f₂ f₃ f₄ : X → Y → ℂ) : ℂ :=
  ∑ p : X × X, ((u p.1 * u p.2 : ℝ) : ℂ) *
    (rectGram v f₁ f₃ p.1 p.2 * star (rectGram v f₄ f₂ p.1 p.2))

theorem rectBox_sq_le {X Y : Type*} [Fintype X] [Fintype Y]
    (u : X → ℝ) (v : Y → ℝ) (f₁ f₂ f₃ f₄ : X → Y → ℂ)
    (hu : ∀ x, 0 ≤ u x) :
    ‖rectBox u v f₁ f₂ f₃ f₄‖ ^ 2 ≤
      rectEnergy u v f₁ f₃ * rectEnergy u v f₄ f₂ := by
  let w (p : X × X) := u p.1 * u p.2
  let F (p : X × X) := rectGram v f₁ f₃ p.1 p.2
  let G (p : X × X) := rectGram v f₄ f₂ p.1 p.2
  have h := norm_square_weighted_gram_le (Finset.univ : Finset (X × X)) w F G
    (fun p _ => mul_nonneg (hu p.1) (hu p.2))
  simpa only [rectBox, rectEnergy, w, F, G, Fintype.sum_prod_type] using h

/-- Fourth-power Cauchy–Schwarz for the weighted rectangular box form. -/
theorem rectBox_fourth_le {X Y : Type*} [Fintype X] [Fintype Y]
    (u : X → ℝ) (v : Y → ℝ) (f₁ f₂ f₃ f₄ : X → Y → ℂ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    ‖rectBox u v f₁ f₂ f₃ f₄‖ ^ 4 ≤
      rectEnergy u v f₁ f₁ * rectEnergy u v f₂ f₂ *
        rectEnergy u v f₃ f₃ * rectEnergy u v f₄ f₄ := by
  calc
    _ = (‖rectBox u v f₁ f₂ f₃ f₄‖ ^ 2) ^ 2 := by ring
    _ ≤ (rectEnergy u v f₁ f₃ * rectEnergy u v f₄ f₂) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (rectBox_sq_le u v f₁ f₂ f₃ f₄ hu) 2
    _ = rectEnergy u v f₁ f₃ ^ 2 * rectEnergy u v f₄ f₂ ^ 2 := by rw [mul_pow]
    _ ≤ (rectEnergy u v f₁ f₁ * rectEnergy u v f₃ f₃) *
          (rectEnergy u v f₄ f₄ * rectEnergy u v f₂ f₂) :=
      mul_le_mul (rectEnergy_mixed_sq_le u v f₁ f₃ hu hv)
        (rectEnergy_mixed_sq_le u v f₄ f₂ hu hv) (sq_nonneg _)
        (mul_nonneg (rectEnergy_nonneg u v f₁ f₁ hu) (rectEnergy_nonneg u v f₃ f₃ hu))
    _ = _ := by ring

end Green17
