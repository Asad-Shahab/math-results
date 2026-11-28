module
public import Green17.PathLaw

/-! Identification of the contracted endpoint transfer with the literal
conditional path experiment at arbitrary finite alphabets. -/
public section
open scoped BigOperators
namespace Green17

@[expose] noncomputable def marginalDensity {L X Y : Type*}
    (w : L → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) (a : L) (x : X) (y : Y) : ℝ :=
  w a x y / (p x * q y)

private lemma commute_two {Y Z T : Type*} [Fintype Y] [Fintype Z] [Fintype T]
    (j : Y → Z → T → ℂ) :
    (∑ y, ∑ z, ∑ t, j y z t) = ∑ t, ∑ y, ∑ z, j y z t := by
  calc
    _ = ∑ y, ∑ t, ∑ z, j y z t := by
      apply Finset.sum_congr rfl
      intro y _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

set_option maxHeartbeats 800000 in
lemma commute_two_with_four {Y Z B C D E : Type*}
    [Fintype Y] [Fintype Z] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (k : Y → Z → B → C → D → E → ℂ) :
    (∑ y, ∑ z, ∑ b, ∑ c, ∑ d, ∑ e, k y z b c d e) =
      ∑ b, ∑ c, ∑ d, ∑ e, ∑ y, ∑ z, k y z b c d e := by
  classical
  calc
    _ = ∑ b, ∑ y, ∑ z, ∑ c, ∑ d, ∑ e, k y z b c d e :=
      commute_two (fun y z b => ∑ c, ∑ d, ∑ e, k y z b c d e)
    _ = ∑ b, ∑ c, ∑ y, ∑ z, ∑ d, ∑ e, k y z b c d e := by
      apply Finset.sum_congr rfl
      intro b _
      exact commute_two (fun y z c => ∑ d, ∑ e, k y z b c d e)
    _ = ∑ b, ∑ c, ∑ d, ∑ y, ∑ z, ∑ e, k y z b c d e := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      exact commute_two (fun y z d => ∑ e, k y z b c d e)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro d _
      exact commute_two (fun y z e => k y z b c d e)

/-- Expanding the tilted path kernel gives precisely the unnormalized sum over
the new label alphabet and the two retained endpoint symbols. -/
theorem three_edge_path_kernel_eq_experiment {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (f : L → ℂ) (g : X → ℂ) (h : Y → ℂ) :
    let K := labelledKernel (fun a x y => (marginalDensity w p q a x y : ℂ)) f
    (∑ x, (p x : ℂ) * (forwardKernel q K
        (adjointKernel p K (forwardKernel q K h)) x * star (g x))) =
      ∑ x, ∑ y, ∑ a : L, ∑ b : L, ∑ c : L,
        (path3Mass w p q (a,b,c) x y : ℂ) *
          (f a * star (f b) * f c * star (g x) * h y) := by
  classical
  dsimp only
  apply Finset.sum_congr rfl
  intro x _
  rw [labelled_path_three_edges]
  simp only [path3Mass, Complex.ofReal_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [commute_two_with_four (fun b a y u v z =>
    (p x : ℂ) *
      ((↑(q b * p a * q y) *
        (↑(marginalDensity w p q u x b * marginalDensity w p q v a b *
          marginalDensity w p q z a y) * (f u * star (f v) * f z) * h y)) * star (g x)))]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro y₁ _
  apply Finset.sum_congr rfl
  intro x₂ _
  have hr := congrArg (fun r : ℝ => (r : ℂ))
    (path3_density_factor (p x) (p x₂) (q y₁) (q y)
      (w a x y₁) (w b x₂ y₁) (w c x₂ y)
      (hp x) (hp x₂) (hq y₁) (hq y))
  simp only [Complex.ofReal_mul] at hr
  unfold marginalDensity
  push_cast at hr ⊢
  linear_combination (f a * star (f b) * f c * star (g x) * h y) * hr

/-- The marginal-relative density kernel is a contraction against the
conditional law when the eliminated test is 1-bounded. -/
theorem labelledKernel_density_column_le {L X Y : Type*}
    [Fintype L] [Fintype X]
    (w : L → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (hw : ∀ l x y, 0 ≤ w l x y)
    (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (hm : ∀ y, ∑ l, ∑ x, w l x y = q y)
    (f : L → ℂ) (hf : ∀ l, ‖f l‖ ≤ 1) (y : Y) :
    ∑ x, p x * ‖labelledKernel (fun a x z => (marginalDensity w p q a x z : ℂ)) f x y‖ ≤ 1 := by
  have hlocal (x : X) :
      ‖labelledKernel (fun a x z => (marginalDensity w p q a x z : ℂ)) f x y‖ ≤
        ∑ l, w l x y / (p x * q y) := by
    unfold labelledKernel
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    have h0 := div_nonneg (hw l x y) (mul_nonneg (hp x).le (hq y).le)
    simp only [marginalDensity, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_of_le_one_right h0 (hf l)
  calc
    _ ≤ ∑ x, p x * ∑ l, w l x y / (p x * q y) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hlocal x) (hp x).le
    _ = ∑ x, ∑ l, w l x y / q y := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro l _
      field_simp [(hp x).ne',(hq y).ne']
    _ = ∑ l, ∑ x, w l x y / q y := Finset.sum_comm
    _ = 1 := sum_conditioned_edge_mass (fun l y' x => w l x y') q y (hq y) (hm y)
/-- The first experiment is the ordinary three-role correlation, with the
same normalization as the labelled three-edge experiment. -/
theorem one_edge_kernel_eq_experiment {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (f : L → ℂ) (g : X → ℂ) (h : Y → ℂ) :
    let K := labelledKernel (fun a x y => (marginalDensity w p q a x y : ℂ)) f
    (∑ x, (p x : ℂ) * (forwardKernel q K h x * star (g x))) =
      ∑ x, ∑ y, ∑ a, (w a x y : ℂ) * (f a * star (g x) * h y) := by
  dsimp only
  unfold forwardKernel labelledKernel marginalDensity
  simp only [Finset.mul_sum, Finset.sum_mul, Complex.ofReal_div, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro a _
  have hx : (p x : ℂ) ≠ 0 := by exact_mod_cast (hp x).ne'
  have hy : (q y : ℂ) ≠ 0 := by exact_mod_cast (hq y).ne'
  field_simp [hx, hy]

/-- Three-edge finite path trick, including the bounded replaced test, in the
literal weighted experiments rather than a surrogate kernel. -/
theorem three_edge_path_correlation {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (hw : ∀ l x y, 0 ≤ w l x y)
    (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ y, q y = 1)
    (hm : ∀ y, ∑ l, ∑ x, w l x y = q y)
    (f : L → ℂ) (g : X → ℂ) (h : Y → ℂ)
    (hf : ∀ l, ‖f l‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) (hh : ∀ y, ‖h y‖ ≤ 1) :
    ∃ h' : Y → ℂ, (∀ y, ‖h' y‖ ≤ 1) ∧
      ‖∑ x, ∑ y, ∑ a, (w a x y : ℂ) * (f a * star (g x) * h y)‖^4 ≤
        ‖∑ x, ∑ y, ∑ a : L, ∑ b : L, ∑ c : L,
          (path3Mass w p q (a,b,c) x y : ℂ) *
            (f a * star (f b) * f c * star (g x) * h' y)‖ := by
  let K := labelledKernel (fun a x y => (marginalDensity w p q a x y : ℂ)) f
  obtain ⟨h', h'1, h'cor⟩ := kernel_path_correlation_transfer p q K g h
    (fun x => (hp x).le) hp1 (fun y => (hq y).le) hq1
    (labelledKernel_density_column_le w p q hw hp hq hm f hf) hg hh
  refine ⟨h', h'1, ?_⟩
  have ha := one_edge_kernel_eq_experiment w p q hp hq f g h
  have hb := three_edge_path_kernel_eq_experiment w p q hp hq f g h'
  change (∑ x, (p x : ℂ) * (forwardKernel q K h x * star (g x))) = _ at ha
  change (∑ x, (p x : ℂ) *
    (forwardKernel q K (adjointKernel p K (forwardKernel q K h')) x * star (g x))) = _ at hb
  rwa [← ha, ← hb]

end Green17
