module
public import Green17.PathBridge
public import Green17.PathMarginals

/-! A transfer valid on the entire finite alphabet, including null symbols. -/
public section
open scoped BigOperators
namespace Green17

private theorem left_nonnegative {L X Y : Type*} [Fintype L] [Fintype Y]
    (w : L → X → Y → ℝ) (hw : ∀ l x y, 0 ≤ w l x y) (x : X) : 0 ≤ leftMass w x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hw _ _ _

private theorem right_nonnegative {L X Y : Type*} [Fintype L] [Fintype X]
    (w : L → X → Y → ℝ) (hw : ∀ l x y, 0 ≤ w l x y) (y : Y) : 0 ≤ rightMass w y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hw _ _ _

private theorem clamp_left {L X Y : Type*} [Fintype L] [Fintype Y]
    (w : L → X → Y → ℝ) (hw : ∀ l x y, 0 ≤ w l x y) (a : L) (x : X) (y : Y) :
    leftMass w x = 0 → w a x y = 0 := by
  intro h
  exact le_antisymm ((edge_le_left_marginal w _ hw (fun _ => rfl) a x y).trans_eq h) (hw _ _ _)

private theorem clamp_right {L X Y : Type*} [Fintype L] [Fintype X]
    (w : L → X → Y → ℝ) (hw : ∀ l x y, 0 ≤ w l x y) (a : L) (x : X) (y : Y) :
    rightMass w y = 0 → w a x y = 0 :=
  clamp_left (fun a y x => w a x y) (fun a y x => hw a x y) a y x

private theorem canonical_density_factor {L X Y : Type*} [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (hw : ∀ l x y, 0 ≤ w l x y)
    (x₀ x₁ : X) (y₀ y₁ : Y) (a b c : L) :
    leftMass w x₀ * rightMass w y₀ * leftMass w x₁ * rightMass w y₁ *
      (marginalDensity w (leftMass w) (rightMass w) a x₀ y₀ *
       marginalDensity w (leftMass w) (rightMass w) b x₁ y₀ *
       marginalDensity w (leftMass w) (rightMass w) c x₁ y₁) =
      w a x₀ y₀ * w b x₁ y₀ * w c x₁ y₁ /
        (rightMass w y₀ * leftMass w x₁) := by
  by_cases h₀ : leftMass w x₀ = 0
  · simp [h₀, clamp_left w hw a x₀ y₀ h₀]
  by_cases h₁ : rightMass w y₀ = 0
  · simp [h₁]
  by_cases h₂ : leftMass w x₁ = 0
  · simp [h₂]
  by_cases h₃ : rightMass w y₁ = 0
  · simp [h₃, clamp_right w hw c x₁ y₁ h₃]
  exact path3_density_factor _ _ _ _ _ _ _
    (lt_of_le_of_ne (left_nonnegative w hw x₀) (fun he => h₀ he.symm))
    (lt_of_le_of_ne (left_nonnegative w hw x₁) (fun he => h₂ he.symm))
    (lt_of_le_of_ne (right_nonnegative w hw y₀) (fun he => h₁ he.symm))
    (lt_of_le_of_ne (right_nonnegative w hw y₁) (fun he => h₃ he.symm))

theorem canonical_three_edge_kernel_eq_experiment {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (hw : ∀ a x y, 0 ≤ w a x y)
    (f : L → ℂ) (g : X → ℂ) (h : Y → ℂ) :
    let K := labelledKernel (fun a x y => (marginalDensity w (leftMass w) (rightMass w) a x y : ℂ)) f
    (∑ x, ((leftMass w) x : ℂ) * (forwardKernel (rightMass w) K
        (adjointKernel (leftMass w) K (forwardKernel (rightMass w) K h)) x * star (g x))) =
      ∑ x, ∑ y, ∑ a : L, ∑ b : L, ∑ c : L,
        (path3Mass w (leftMass w) (rightMass w) (a,b,c) x y : ℂ) *
          (f a * star (f b) * f c * star (g x) * h y) := by
  classical
  dsimp only
  apply Finset.sum_congr rfl
  intro x _
  rw [labelled_path_three_edges]
  simp only [path3Mass, Complex.ofReal_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [commute_two_with_four (fun b a y u v z =>
    ((leftMass w) x : ℂ) *
      ((↑((rightMass w) b * (leftMass w) a * (rightMass w) y) *
        (↑(marginalDensity w (leftMass w) (rightMass w) u x b * marginalDensity w (leftMass w) (rightMass w) v a b *
          marginalDensity w (leftMass w) (rightMass w) z a y) * (f u * star (f v) * f z) * h y)) * star (g x)))]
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
    (canonical_density_factor w hw x x₂ y₁ y a b c)
  simp only [Complex.ofReal_mul] at hr
  unfold marginalDensity at hr ⊢
  push_cast at hr ⊢
  linear_combination (f a * star (f b) * f c * star (g x) * h y) * hr


theorem canonical_one_edge_kernel_eq_experiment {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (hw : ∀ a x y, 0 ≤ w a x y)
    (f : L → ℂ) (g : X → ℂ) (h : Y → ℂ) :
    let K := labelledKernel (fun a x y => (marginalDensity w (leftMass w) (rightMass w) a x y : ℂ)) f
    (∑ x, (leftMass w x : ℂ) * (forwardKernel (rightMass w) K h x * star (g x))) =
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
  by_cases hx : leftMass w x = 0
  · simp [hx, clamp_left w hw a x y hx]
  by_cases hy : rightMass w y = 0
  · simp [hy, clamp_right w hw a x y hy]
  have hx' : ((leftMass w x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx
  have hy' : ((rightMass w y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hy
  field_simp

theorem canonical_density_column_le {L X Y : Type*} [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (hw : ∀ a x y, 0 ≤ w a x y)
    (f : L → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (y : Y) :
    ∑ x, leftMass w x *
      ‖labelledKernel (fun a x z => (marginalDensity w (leftMass w) (rightMass w) a x z : ℂ)) f x y‖ ≤ 1 := by
  have hl (x : X) : 0 ≤ leftMass w x := left_nonnegative w hw x
  have hr : 0 ≤ rightMass w y := right_nonnegative w hw y
  have hlocal (x : X) :
      ‖labelledKernel (fun a x z => (marginalDensity w (leftMass w) (rightMass w) a x z : ℂ)) f x y‖ ≤
        ∑ l, w l x y / (leftMass w x * rightMass w y) := by
    unfold labelledKernel
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    have h0 := div_nonneg (hw l x y) (mul_nonneg (hl x) hr)
    simp only [marginalDensity, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_of_le_one_right h0 (hf l)
  calc
    _ ≤ ∑ x, leftMass w x * ∑ l, w l x y / (leftMass w x * rightMass w y) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hlocal x) (hl x)
    _ = ∑ x, ∑ l, w l x y / rightMass w y := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro l _
      by_cases hx : leftMass w x = 0
      · simp [hx, clamp_left w hw l x y hx]
      by_cases hy : rightMass w y = 0
      · simp [hy]
      field_simp
    _ = ∑ l, ∑ x, w l x y / rightMass w y := Finset.sum_comm
    _ ≤ 1 := by
      rcases hr.eq_or_lt with he | hpos
      · simp [he.symm]
      · rw [sum_conditioned_edge_mass (fun a y x => w a x y) (rightMass w) y hpos rfl]

/-- The true path experiment retains the fourth-power correlation for any
normalized finite nonnegative law, without full support assumptions. -/
theorem canonical_three_edge_path_correlation {L X Y : Type*}
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ)
    (hw : ∀ a x y, 0 ≤ w a x y) (hw₁ : (∑ a, ∑ x, ∑ y, w a x y) = 1)
    (f : L → ℂ) (g : X → ℂ) (h : Y → ℂ)
    (hf : ∀ l, ‖f l‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) (hh : ∀ y, ‖h y‖ ≤ 1) :
    ∃ h' : Y → ℂ, (∀ y, ‖h' y‖ ≤ 1) ∧
      ‖∑ x, ∑ y, ∑ a, (w a x y : ℂ) * (f a * star (g x) * h y)‖ ^ 4 ≤
        ‖∑ x, ∑ y, ∑ a : L, ∑ b : L, ∑ c : L,
          (canonicalPathMass w (a,b,c) x y : ℂ) *
            (f a * star (f b) * f c * star (g x) * h' y)‖ := by
  let p := leftMass w
  let q := rightMass w
  let K := labelledKernel (fun a x y => (marginalDensity w p q a x y : ℂ)) f
  have hp₁ : (∑ x, p x) = 1 := by
    dsimp only [p, leftMass]
    rwa [Finset.sum_comm]
  have hq₁ : (∑ y, q y) = 1 := by
    dsimp only [q, rightMass]
    rw [Finset.sum_comm]
    simp_rw [show ∀ a : L, (∑ y, ∑ x, w a x y) = ∑ x, ∑ y, w a x y from fun _ => Finset.sum_comm]
    exact hw₁
  obtain ⟨h',hb,hcor⟩ := kernel_path_correlation_transfer p q K g h
    (left_nonnegative w hw) hp₁ (right_nonnegative w hw) hq₁
    (canonical_density_column_le w hw f hf) hg hh
  refine ⟨h',hb,?_⟩
  have ha := canonical_one_edge_kernel_eq_experiment w hw f g h
  have hb' := canonical_three_edge_kernel_eq_experiment w hw f g h'
  change (∑ x, (p x : ℂ) * (forwardKernel q K h x * star (g x))) = _ at ha
  change (∑ x, (p x : ℂ) *
    (forwardKernel q K (adjointKernel p K (forwardKernel q K h')) x * star (g x))) = _ at hb'
  change ‖_‖ ^ 4 ≤ ‖∑ x, ∑ y, ∑ a : L, ∑ b : L, ∑ c : L,
          (path3Mass w p q (a,b,c) x y : ℂ) *
            (f a * star (f b) * f c * star (g x) * h' y)‖
  rwa [← ha, ← hb']

end Green17
