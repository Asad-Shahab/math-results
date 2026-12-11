module
public import Green17.PathBridgeFinite

/-! The full alphabet finite transfer commutes with tensor powers. -/
public section
open scoped BigOperators
namespace Green17

@[expose] noncomputable def productAtomMass {I L X Y : Type*} [Fintype I]
    (w : I → L → X → Y → ℝ) (l : I → L) (x : I → X) (y : I → Y) : ℝ :=
  ∏ i, w i (l i) (x i) (y i)

theorem productAtomMass_total {I L X Y : Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [Fintype X] [Fintype Y] (w : I → L → X → Y → ℝ)
    (hw : ∀ i, (∑ l, ∑ x, ∑ y, w i l x y) = 1) :
    (∑ l, ∑ x, ∑ y, productAtomMass w l x y) = 1 := by
  unfold productAtomMass
  simp_rw [show ∀ l : I → L, (∑ x : I → X, ∑ y : I → Y, ∏ i, w i (l i) (x i) (y i)) =
    ∏ i, ∑ x : X, ∑ y : Y, w i (l i) x y from fun l => sum_two_words_prod (fun i => w i (l i))]
  rw [← Fintype.prod_sum (fun i l => ∑ x : X, ∑ y : Y, w i l x y)]
  simp [hw]

theorem productAtomMass_left {I L X Y : Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [Fintype Y] (w : I → L → X → Y → ℝ) (x : I → X) :
    leftMass (productAtomMass w) x = ∏ i, leftMass (w i) (x i) :=
  sum_two_words_prod (fun i l y => w i l (x i) y)

theorem productAtomMass_right {I L X Y : Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [Fintype X] (w : I → L → X → Y → ℝ) (y : I → Y) :
    rightMass (productAtomMass w) y = ∏ i, rightMass (w i) (y i) :=
  sum_two_words_prod (fun i l x => w i l x (y i))

theorem canonicalPathMass_product {I L X Y : Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [Fintype X] [Fintype Y]
    (w : I → L → X → Y → ℝ) (l : Triple (I → L)) (x : I → X) (y : I → Y) :
    canonicalPathMass (productAtomMass w) l x y =
      ∏ i, canonicalPathMass (w i) (l.1 i,l.2.1 i,l.2.2 i) (x i) (y i) := by
  unfold canonicalPathMass
  have hL : leftMass (productAtomMass w) = (fun x => ∏ i, leftMass (w i) (x i)) :=
    funext (productAtomMass_left w)
  have hR : rightMass (productAtomMass w) = (fun y => ∏ i, rightMass (w i) (y i)) :=
    funext (productAtomMass_right w)
  rw [hL, hR]
  exact path3Mass_tensor w (fun i => leftMass (w i)) (fun i => rightMass (w i)) l x y

/-- Exchange a triple of words with one word of triples. -/
@[expose] def packTripleWords (I L : Type*) : Triple (I → L) ≃ (I → Triple L) where
  toFun x i := (x.1 i,x.2.1 i,x.2.2 i)
  invFun x := (fun i => (x i).1,fun i => (x i).2.1,fun i => (x i).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Alternating product of the three word tests along the path labels. -/
@[expose] def pathWordTest {I L : Type*} (f : (I → L) → ℂ) (x : I → Triple L) : ℂ :=
  f (fun i => (x i).1) * star (f (fun i => (x i).2.1)) * f (fun i => (x i).2.2)

theorem pathWordTest_bounded {I L : Type*} (f : (I → L) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (x : I → Triple L) : ‖pathWordTest f x‖ ≤ 1 := by
  simp only [pathWordTest, norm_mul, norm_star]
  calc
    _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul (hf _) (hf _) (norm_nonneg _) zero_le_one)
      (hf _) (norm_nonneg _) (by norm_num)
    _ = 1 := by norm_num

theorem productPath_correlation {I L X Y : Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [Fintype X] [Fintype Y]
    (w : I → L → X → Y → ℝ)
    (hw : ∀ i l x y, 0 ≤ w i l x y) (hw₁ : ∀ i, (∑ l, ∑ x, ∑ y, w i l x y) = 1)
    (f : (I → L) → ℂ) (g : (I → X) → ℂ) (h : (I → Y) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) (hh : ∀ x, ‖h x‖ ≤ 1) :
    ∃ h' : (I → Y) → ℂ, (∀ y, ‖h' y‖ ≤ 1) ∧
      ‖∑ x, ∑ y, ∑ l, (productAtomMass w l x y : ℂ) * (f l * g x * h y)‖ ^ 4 ≤
        ‖∑ x, ∑ y, ∑ l, (productAtomMass (fun i => canonicalPathMass (w i)) l x y : ℂ) *
          (pathWordTest f l * g x * h' y)‖ := by
  obtain ⟨h',h'₀,H⟩ := canonical_three_edge_path_correlation (productAtomMass w)
    (fun l x y => Finset.prod_nonneg fun i _ => hw i (l i) (x i) (y i))
    (productAtomMass_total w hw₁) f (fun x => star (g x)) h hf
    (fun x => by simpa only [norm_star] using hg x) hh
  simp only [star_star] at H
  refine ⟨h',h'₀,H.trans_eq ?_⟩
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  let F (l : Triple (I → L)) :=
    (canonicalPathMass (productAtomMass w) l x y : ℂ) *
      (f l.1 * star (f l.2.1) * f l.2.2 * g x * h' y)
  calc
    _ = ∑ l : Triple (I → L), F l := by simp only [Fintype.sum_prod_type, Triple, F]
    _ = _ := by
      apply Fintype.sum_equiv (packTripleWords I L)
      intro l
      dsimp only [F]
      rw [canonicalPathMass_product]
      rfl

end Green17
