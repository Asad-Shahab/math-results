module
public import Green17.PathCorrelation

/-! Finite path laws: unnormalized endpoint weights and the exact contracted
complex transfer kernel. -/
public section
open scoped BigOperators
namespace Green17

/-- Replace the middle role by its weighted endpoint-dependent test. -/
@[expose] noncomputable def labelledKernel {L X Y : Type*} [Fintype L]
    (w : L → X → Y → ℂ) (f : L → ℂ) (x : X) (y : Y) : ℂ :=
  ∑ l, w l x y * f l

/-- Averaging labels independently at each edge of the path gives the
three successive endpoint-kernel operators. -/
theorem labelled_path_three_edges {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y] (p : X → ℝ) (q : Y → ℝ)
    (w : L → X → Y → ℝ) (f : L → ℂ) (h : Y → ℂ) (x : X) :
    forwardKernel q (labelledKernel (fun l x y => (w l x y : ℂ)) f)
      (adjointKernel p (labelledKernel (fun l x y => (w l x y : ℂ)) f)
        (forwardKernel q (labelledKernel (fun l x y => (w l x y : ℂ)) f) h)) x =
      ∑ y₁ : Y, ∑ x₂ : X, ∑ y₂ : Y,
        ((q y₁ * p x₂ * q y₂ : ℝ) : ℂ) *
          ((∑ a : L, ∑ b : L, ∑ c : L,
            ((w a x y₁ * w b x₂ y₁ * w c x₂ y₂ : ℝ) : ℂ) *
              (f a * star (f b) * f c)) * h y₂) := by
  classical
  unfold forwardKernel adjointKernel labelledKernel
  have hc (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  simp only [star_sum, star_mul, hc, Complex.ofReal_mul]
  -- Exchange one level at a time, keeping the three endpoint indices outermost.
  apply Finset.sum_congr rfl
  intro y₁ _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x₂ _
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y₂ _
  have hprod :
      (∑ a : L, (w a x y₁ : ℂ) * f a) *
      (∑ b : L, star (f b) * (w b x₂ y₁ : ℂ)) *
      (∑ c : L, (w c x₂ y₂ : ℂ) * f c) =
      ∑ a : L, ∑ b : L, ∑ c : L,
        (w a x y₁ : ℂ) * (w b x₂ y₁ : ℂ) * (w c x₂ y₂ : ℂ) *
          (f a * star (f b) * f c) := by
    rw [mul_assoc, Finset.sum_mul_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [← hprod]
  ring

/-- Fubini and finite product factoring over two internal words. -/
theorem sum_two_words_prod {I X Y R : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
    [CommSemiring R] (k : I → X → Y → R) :
    (∑ x : I → X, ∑ y : I → Y, ∏ i, k i (x i) (y i)) =
      ∏ i, ∑ x : X, ∑ y : Y, k i x y := by
  classical
  calc
    _ = ∑ x : I → X, ∏ i, ∑ y : Y, k i (x i) y := by
      apply Finset.sum_congr rfl
      intro x _
      exact (Fintype.prod_sum (fun i y => k i (x i) y)).symm
    _ = _ := (Fintype.prod_sum (fun i x => ∑ y, k i x y)).symm

/-- The path trick commutes with independent tensor powers exactly, including
the conditioning denominators. -/
theorem path3Mass_tensor {I L X Y : Type*}
    [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
    (w : I → L → X → Y → ℝ) (p : I → X → ℝ) (q : I → Y → ℝ)
    (l : Triple (I → L)) (x : I → X) (y : I → Y) :
    path3Mass (fun l' x' y' => ∏ i, w i (l' i) (x' i) (y' i))
      (fun x' => ∏ i, p i (x' i)) (fun y' => ∏ i, q i (y' i)) l x y =
        ∏ i, path3Mass (w i) (p i) (q i) (l.1 i,l.2.1 i,l.2.2 i) (x i) (y i) := by
  classical
  unfold path3Mass
  calc
    _ = ∑ b : I → Y, ∑ a : I → X, ∏ i,
        w i (l.1 i) (x i) (b i) * w i (l.2.1 i) (a i) (b i) *
          w i (l.2.2 i) (a i) (y i) / (q i (b i) * p i (a i)) := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.prod_div_distrib]
      simp only [Finset.prod_mul_distrib]
    _ = _ := sum_two_words_prod (fun i (b : Y) (a : X) =>
      w i (l.1 i) (x i) b * w i (l.2.1 i) a b * w i (l.2.2 i) a (y i) / (q i b * p i a))

/-- Convert product-marginal densities into the actual conditional path
weight. Positivity of endpoint marginals is the only cancellation assumption. -/
theorem path3_density_factor (p₀ p₁ q₀ q₁ e₀ e₁ e₂ : ℝ)
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) :
    p₀ * q₀ * p₁ * q₁ *
        ((e₀ / (p₀*q₀)) * (e₁ / (p₁*q₀)) * (e₂ / (p₁*q₁))) =
      e₀ * e₁ * e₂ / (q₀*p₁) := by
  field_simp

/-- A conditional kernel row has total mass one before the labels are
integrated against any complex test. -/
theorem sum_conditioned_edge_mass {L X Y : Type*} [Fintype L] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (x : X)
    (hp : 0 < p x) (hm : ∑ l, ∑ y, w l x y = p x) :
    ∑ l, ∑ y, w l x y / p x = 1 := by
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [hm, mul_inv_cancel₀ hp.ne']

/-- The three-edge construction preserves the joint law of its first edge.
Written in chronological summation order, no exchange of dependent
conditionals is needed. -/
theorem consecutive_path_retains_first_edge {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (hpM : ∀ x, ∑ l, ∑ y, w l x y = p x)
    (hqM : ∀ y, ∑ l, ∑ x, w l x y = q y)
    (a : L) (x : X) (y : Y) :
    (∑ b : L, ∑ x' : X, ∑ c : L, ∑ y' : Y,
      w a x y * (w b x' y / q y) * (w c x' y' / p x')) = w a x y := by
  have hpN (x' : X) : (∑ c : L, ∑ y' : Y, w c x' y' / p x') = 1 :=
    sum_conditioned_edge_mass w p x' (hp x') (hpM x')
  have hqN : (∑ b : L, ∑ x' : X, w b x' y / q y) = 1 :=
    sum_conditioned_edge_mass (fun l y' x' => w l x' y') q y (hq y) (hqM y)
  simp_rw [← Finset.mul_sum, hpN, mul_one]
  simp_rw [← Finset.mul_sum, hqN, mul_one]

end Green17
