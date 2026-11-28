module
public import Green17.RestrictionEnergy

/-! Freezing an extra block cannot reduce the expected **squared** optimal
product overlap; the frozen test factors have unit second moment. -/
public section
open scoped BigOperators
namespace Green17

theorem finiteWeightedInner_rect_right {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (f : A → B → ℂ) (p : A → ℂ) (q : B → ℂ) :
    finiteWeightedInner (fun x : A × B => u x.1 * v x.2)
      (fun x => f x.1 x.2) (fun x => p x.1 * q x.2) =
    finiteWeightedInner u (fun a => finiteWeightedInner v (f a) q) p := by
  unfold finiteWeightedInner
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Complex.ofReal_mul, star_mul]
  ring

theorem finiteWeightedInner_norm_sq_le_weightedSq {A : Type*} [Fintype A]
    (u : A → ℝ) (f p : A → ℂ) (hu : ∀ a, 0 ≤ u a) :
    ‖finiteWeightedInner u f p‖^2 ≤
      (∑ a, u a * ‖f a‖^2) * (∑ a, u a * ‖p a‖^2) := by
  have htri : ‖finiteWeightedInner u f p‖ ≤ ∑ a, u a * (‖f a‖ * ‖p a‖) := by
    unfold finiteWeightedInner
    refine (norm_sum_le _ _).trans ?_
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro a _
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hu a)]
  have hcs := sum_sq_le_sum_mul_sum_of_pointwise Finset.univ u
    (fun a => ‖f a‖ * ‖p a‖) (fun a => ‖f a‖^2) (fun a => ‖p a‖^2)
    (fun a _ => hu a) (fun a _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun a _ => sq_nonneg _) (fun a _ => sq_nonneg _)
    (fun a _ => by rw [mul_pow])
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs

theorem wordProduct_overlap_sq_le_freeze_left {I J S : Type*}
    [Fintype I] [Fintype J] [Fintype S] [DecidableEq I] [DecidableEq J]
    (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ)
    (p : I → S → ℂ) (q : J → S → ℂ)
    (hw : ∀ i a, 0 ≤ w i a)
    (hp : unitCoordinateFactors (fun i => w (Sum.inl i)) p) :
    ‖finiteWeightedInner (fun x : I ⊕ J → S => ∏ i, w i (x i))
      f (wordProductTest (Sum.elim p q))‖^2 ≤
    ∑ x : I → S, (∏ i, w (Sum.inl i) (x i)) *
      ‖finiteWeightedInner (fun y : J → S => ∏ j, w (Sum.inr j) (y j))
        (restrictSumLeft f x) (wordProductTest q)‖^2 := by
  rw [wordInner_sum_blocks]
  simp only [wordProductTest_sum, Sum.elim_inl, Sum.elim_inr]
  rw [finiteWeightedInner_rect_right
    (fun x : I → S => ∏ i, w (Sum.inl i) (x i))
    (fun y : J → S => ∏ j, w (Sum.inr j) (y j))
    (fun x y => f (Sum.elim x y)) (wordProductTest p) (wordProductTest q)]
  have hs := finiteWeightedInner_norm_sq_le_weightedSq
    (fun x : I → S => ∏ i, w (Sum.inl i) (x i))
    (fun x => finiteWeightedInner (fun y : J → S => ∏ j, w (Sum.inr j) (y j))
      (restrictSumLeft f x) (wordProductTest q)) (wordProductTest p)
    (fun x => Finset.prod_nonneg fun i _ => hw _ _)
  have hE := wordL2Energy_productTest (fun i : I => w (Sum.inl i)) p hp
  unfold wordL2Energy at hE
  rw [hE, mul_one] at hs
  exact hs

/-- Use the supremum of squared overlaps, to avoid any finite-dimensional
maximizer hypothesis in restriction inequalities. -/
@[expose] noncomputable def wordProductOverlapSq {I S : Type*} [Fintype I]
    [Fintype S] [DecidableEq I] (w : I → S → ℝ) (f : (I → S) → ℂ) : ℝ :=
  sSup {r | ∃ p : I → S → ℂ, unitCoordinateFactors w p ∧
    r = ‖finiteWeightedInner (fun x : I → S => ∏ i, w i (x i))
      f (wordProductTest p)‖^2}

theorem wordProductOverlapSq_test_bdd {I S : Type*} [Fintype I]
    [Fintype S] [DecidableEq I] (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) :
    BddAbove {r | ∃ p : I → S → ℂ, unitCoordinateFactors w p ∧
      r = ‖finiteWeightedInner (fun x : I → S => ∏ i, w i (x i))
        f (wordProductTest p)‖^2} := by
  refine ⟨wordL2Energy w f, ?_⟩
  rintro r ⟨p,hp,rfl⟩
  have h := finiteWeightedInner_norm_sq_le_weightedSq (fun x : I → S => ∏ i, w i (x i))
    f (wordProductTest p) (fun x => Finset.prod_nonneg fun i _ => hw _ _)
  change _ ≤ wordL2Energy w f * wordL2Energy w (wordProductTest p) at h
  rw [wordL2Energy_productTest w p hp, mul_one] at h
  exact h

theorem wordProductOverlapSq_test_le {I S : Type*} [Fintype I]
    [Fintype S] [DecidableEq I] (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) (p : I → S → ℂ) (hp : unitCoordinateFactors w p) :
    ‖finiteWeightedInner (fun x : I → S => ∏ i, w i (x i)) f (wordProductTest p)‖^2
      ≤ wordProductOverlapSq w f :=
  le_csSup (wordProductOverlapSq_test_bdd w f hw) ⟨p,hp,rfl⟩

theorem wordProductOverlapSq_factor_one {I S : Type*} [Fintype S]
    (w : I → S → ℝ) (h1 : ∀ i, ∑ a, w i a = 1) :
    unitCoordinateFactors w (fun _ _ => 1) := by
  intro i
  simpa using h1 i

theorem wordProductOverlapSq_nonneg {I S : Type*} [Fintype I]
    [Fintype S] [DecidableEq I] (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) (h1 : ∀ i, ∑ a, w i a = 1) :
    0 ≤ wordProductOverlapSq w f :=
  (sq_nonneg _).trans (wordProductOverlapSq_test_le w f hw _ (wordProductOverlapSq_factor_one w h1))

theorem wordProductOverlapSq_le_freeze_left {I J S : Type*}
    [Fintype I] [Fintype J] [Fintype S] [DecidableEq I] [DecidableEq J]
    (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) (h1 : ∀ i, ∑ a, w i a = 1) :
    wordProductOverlapSq w f ≤
      ∑ x : I → S, (∏ i, w (Sum.inl i) (x i)) *
        wordProductOverlapSq (fun j => w (Sum.inr j)) (restrictSumLeft f x) := by
  unfold wordProductOverlapSq at ⊢
  apply csSup_le
  · exact ⟨_, fun _ _ => 1, wordProductOverlapSq_factor_one w h1, rfl⟩
  · rintro r ⟨p,hp,rfl⟩
    let pL (i : I) := p (Sum.inl i)
    let pR (j : J) := p (Sum.inr j)
    have he : Sum.elim pL pR = p := by funext i; cases i <;> rfl
    rw [← he]
    refine (wordProduct_overlap_sq_le_freeze_left w f pL pR hw (fun i => hp (Sum.inl i))).trans ?_
    apply Finset.sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left
      (wordProductOverlapSq_test_le _ _ (fun j a => hw (Sum.inr j) a) pR
        (fun j => hp (Sum.inr j)))
      (Finset.prod_nonneg fun i _ => hw (Sum.inl i) _)

end Green17
#print axioms Green17.finiteWeightedInner_rect_right
#print axioms Green17.finiteWeightedInner_norm_sq_le_weightedSq
#print axioms Green17.wordProduct_overlap_sq_le_freeze_left
#print axioms Green17.wordProductOverlapSq_test_bdd
#print axioms Green17.wordProductOverlapSq_test_le
#print axioms Green17.wordProductOverlapSq_nonneg
#print axioms Green17.wordProductOverlapSq_le_freeze_left
