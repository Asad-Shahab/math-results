module
public import Green17.TensorPathTransfer
public import Green17.ProductMarginal

/-! Apply the exact finite tensor path transfer in the three specified roles. -/
public section
open scoped BigOperators
namespace Green17

@[expose] noncomputable def tensorCorr {I L X Y : Type*} [Fintype I] [DecidableEq I] [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (f : (I → L) → ℂ) (g : (I → X) → ℂ) (h : (I → Y) → ℂ) : ℂ :=
  ∑ x, ∑ y, ∑ l, (productAtomMass (fun _ : I => w) l x y : ℂ) * (f l * g x * h y)

theorem tensorCorr_swap_right {I L X Y : Type*} [Fintype I] [DecidableEq I] [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (f : (I → L) → ℂ) (g : (I → X) → ℂ) (h : (I → Y) → ℂ) :
    tensorCorr w f g h = tensorCorr (fun y x l => w l x y) h g f := by
  unfold tensorCorr
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro y _
  simp only [productAtomMass]
  ring

theorem tensorCorr_swap_left {I L X Y : Type*} [Fintype I] [DecidableEq I] [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (f : (I → L) → ℂ) (g : (I → X) → ℂ) (h : (I → Y) → ℂ) :
    tensorCorr w f g h = tensorCorr (fun x l y => w l x y) g f h := by
  unfold tensorCorr
  calc
    _ = ∑ x, ∑ l, ∑ y, (productAtomMass (fun _ : I => w) l x y : ℂ) * (f l * g x * h y) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ l, ∑ x, ∑ y, (productAtomMass (fun _ : I => w) l x y : ℂ) * (f l * g x * h y) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      simp only [productAtomMass]
      ring

theorem tensorCorr_path_transfer {I L X Y : Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (hw : ∀ a x y, 0 ≤ w a x y)
    (ht : (∑ a, ∑ x, ∑ y, w a x y) = 1)
    (f : (I → L) → ℂ) (g : (I → X) → ℂ) (h : (I → Y) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) (hh : ∀ x, ‖h x‖ ≤ 1) :
    ∃ h' : (I → Y) → ℂ, (∀ y, ‖h' y‖ ≤ 1) ∧
      ‖tensorCorr w f g h‖ ^ 4 ≤
        ‖tensorCorr (canonicalPathMass w) (pathWordTest f) g h'‖ :=
  productPath_correlation (fun _ : I => w) (fun _ => hw) (fun _ => ht) f g h hf hg hh

private theorem first_ternary_rotate {I : Type*} [Fintype I] [DecidableEq I]
    (f h : (I → Sym3) → ℂ) (g : (I → Triple Sym3) → ℂ) :
    tensorCorr (canonicalPathMass ternaryBaseMass) g f h =
      tensorCorr ternaryPathMassOne h f g :=
  tensorCorr_swap_right (canonicalPathMass ternaryBaseMass) g f h

theorem tensorCorr_swap_endpoints {I L X Y : Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [Fintype X] [Fintype Y]
    (w : L → X → Y → ℝ) (f : (I → L) → ℂ) (g : (I → X) → ℂ) (h : (I → Y) → ℂ) :
    tensorCorr w f g h = tensorCorr (fun l y x => w l x y) f h g := by
  unfold tensorCorr
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro l _
  simp only [productAtomMass]
  ring

private theorem second_ternary_rotate {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → Sym3) → ℂ) (g h : (I → Triple Sym3) → ℂ) :
    tensorCorr (canonicalPathMass ternaryPathMassOne) h f g =
      tensorCorr ternaryPathMassTwo f g h := by
  calc
    _ = tensorCorr (fun x z y => canonicalPathMass ternaryPathMassOne z x y) f h g :=
      tensorCorr_swap_left (canonicalPathMass ternaryPathMassOne) h f g
    _ = _ := tensorCorr_swap_endpoints (fun x z y => canonicalPathMass ternaryPathMassOne z x y) f h g

set_option maxHeartbeats 400000 in
/-- Three exact transfers control the initial correlation to power 64. -/
theorem ternary_three_path_transfer {I : Type*} [Fintype I] [DecidableEq I]
    (f g h : (I → Sym3) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hg : ∀ x, ‖g x‖ ≤ 1) (hh : ∀ x, ‖h x‖ ≤ 1) :
    ∃ g' h' : (I → Triple Sym3) → ℂ, (∀ x, ‖g' x‖ ≤ 1) ∧ (∀ x, ‖h' x‖ ≤ 1) ∧
      ‖tensorCorr ternaryBaseMass g f h‖ ^ 64 ≤
        ‖tensorCorr (canonicalPathMass ternaryPathMassTwo) (pathWordTest f) g' h'‖ := by
  obtain ⟨h₁,hh₁,H₁⟩ := tensorCorr_path_transfer (I := I) (L := Sym3) (X := Sym3) (Y := Sym3)
    ternaryBaseMass ternaryBaseMass_nonneg ternaryBaseMass_total g f h hg hf hh
  rw [first_ternary_rotate f h₁ (pathWordTest g)] at H₁
  obtain ⟨g₂,hg₂,H₂⟩ := tensorCorr_path_transfer (I := I) (L := Sym3) (X := Sym3) (Y := Triple Sym3)
    ternaryPathMassOne ternaryPathMassOne_nonneg ternaryPathMassOne_total
    h₁ f (pathWordTest g) hh₁ hf (pathWordTest_bounded g hg)
  rw [second_ternary_rotate f g₂ (pathWordTest h₁)] at H₂
  obtain ⟨g₃,hg₃,H₃⟩ := tensorCorr_path_transfer (I := I) (L := Sym3) (X := Triple Sym3) (Y := Triple Sym3)
    ternaryPathMassTwo ternaryPathMassTwo_nonneg ternaryPathMassTwo_total
    f g₂ (pathWordTest h₁) hf hg₂ (pathWordTest_bounded h₁ hh₁)
  refine ⟨g₂, g₃, hg₂, hg₃, ?_⟩
  have H₁₂ := (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) 4) H₁ 4).trans H₂
  calc
    _ = ((‖tensorCorr ternaryBaseMass g f h‖ ^ 4) ^ 4) ^ 4 := by simp only [← pow_mul]
    _ ≤ ‖tensorCorr ternaryPathMassTwo f g₂ (pathWordTest h₁)‖ ^ 4 :=
      pow_le_pow_left₀ (pow_nonneg (pow_nonneg (norm_nonneg _) 4) 4) H₁₂ 4
    _ ≤ _ := H₃

@[expose] def packPathAtoms (I : Type*) :
    ((I → Triple Sym3) × (I → Triple Sym3) × (I → Triple Sym3)) ≃ (I → SymmetricPathAtom) where
  toFun p i := ((p.2.2 i).1,(p.2.2 i).2.1,(p.2.2 i).2.2,(p.1 i,p.2.1 i))
  invFun a := (fun i => roleEndY (a i),fun i => roleEndZ (a i),
    fun i => ((a i).1,roleMiddle (a i),(a i).2.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

theorem concrete_ternary_postpath_tensorCorr {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → Sym3) → ℂ) (g h : (I → Triple Sym3) → ℂ) :
    tensorCorr (canonicalPathMass ternaryPathMassTwo) (pathWordTest f) g h =
      ∑ x : I → SymmetricPathAtom, (∏ i, (ternaryPathMassThree (x i) : ℂ)) *
        ((f (outerWordPair x).1 * f (outerWordPair x).2) *
          (star (f (fun i => roleMiddle (x i))) *
            g (fun i => roleEndY (x i)) * h (fun i => roleEndZ (x i)))) := by
  let F (p : (I → Triple Sym3) × (I → Triple Sym3) × (I → Triple Sym3)) :=
    (productAtomMass (fun _ : I => canonicalPathMass ternaryPathMassTwo) p.2.2 p.1 p.2.1 : ℂ) *
      (pathWordTest f p.2.2 * g p.1 * h p.2.1)
  calc
    _ = ∑ p, F p := by simp only [Fintype.sum_prod_type, tensorCorr, F]
    _ = _ := by
      apply Fintype.sum_equiv (packPathAtoms I)
      intro p
      simp only [F, productAtomMass, pathWordTest, packPathAtoms, Equiv.coe_fn_mk,
        ternaryPathMassThree, outerWordPair, roleMiddle, roleEndY, roleEndZ, Complex.ofReal_prod]
      ring

theorem uniformRestrictionSwapMean_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    (α : ℝ) (ha : 0 ≤ α) (hb : α ≤ 1) (f : (I → Sym3) → ℂ) :
    0 ≤ uniformRestrictionSwapMean α f :=
  Finset.sum_nonneg fun m _ => mul_nonneg (mixtureMaskMass_nonneg α ha hb m)
    (Finset.sum_nonneg fun _ _ => mul_nonneg
      (Finset.prod_nonneg fun _ _ => symUniform_nonneg _ _)
      (wordSwapEnergy_nonneg _ _ _ symUniform_nonneg))

/-- BKLM's correlation-to-restricted-swap implication, in the specific
uniform ternary progression law and with a dimension-independent power. -/
theorem ternary_correlation_to_restricted_swap :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (f g h : (I → Sym3) → ℂ),
      (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
      ‖tensorCorr ternaryBaseMass g f h‖ ^ 128 ≤ uniformRestrictionSwapMean α f := by
  obtain ⟨α,hα,hα',H⟩ := concrete_ternary_postpath_correlation_bound
  refine ⟨α,hα,hα',?_⟩
  intro I _ _ f g h hf hg hh
  obtain ⟨g',h',hg',hh',ht⟩ := ternary_three_path_transfer f g h hf hg hh
  have hp := H f g' h' hf hg' hh'
  rw [← concrete_ternary_postpath_tensorCorr f g' h'] at hp
  apply le_of_pow_le_pow_left₀ two_ne_zero (uniformRestrictionSwapMean_nonneg α hα.le hα'.le f)
  calc
    _ = (‖tensorCorr ternaryBaseMass g f h‖ ^ 64) ^ 4 := by ring
    _ ≤ _ := (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) 64) ht 4).trans hp

end Green17
