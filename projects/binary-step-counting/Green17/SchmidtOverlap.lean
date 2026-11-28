module
public import Green17.NearSwapStep

/-! Exact survival of a chosen Schmidt component in product overlap. -/
public section
open scoped BigOperators
namespace Green17

theorem finiteWeightedInner_sum_left {A K : Type*} [Fintype A] [Fintype K]
    (w : A → ℝ) (F : K → A → ℂ) (c : K → ℂ) (g : A → ℂ) :
    finiteWeightedInner w (fun a => ∑ k, c k * F k a) g =
      ∑ k, c k * finiteWeightedInner w (F k) g := by
  unfold finiteWeightedInner
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem finiteWeightedInner_rect_prod {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (f g : A → ℂ) (h k : B → ℂ) :
    finiteWeightedInner (fun p : A × B => u p.1 * v p.2)
      (fun p => f p.1 * h p.2) (fun p => g p.1 * k p.2) =
      finiteWeightedInner u f g * finiteWeightedInner v h k := by
  unfold finiteWeightedInner
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [Complex.ofReal_mul, star_mul]
  ring

/-- Transform the weighted inner product to the two rectangular blocks. -/
theorem wordInner_sum_blocks {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J]
    (w : I ⊕ J → S → ℝ) (f g : (I ⊕ J → S) → ℂ) :
    finiteWeightedInner (fun z : I ⊕ J → S => ∏ i, w i (z i)) f g =
      finiteWeightedInner
        (fun p : (I → S) × (J → S) => (∏ i, w (Sum.inl i) (p.1 i)) * (∏ j, w (Sum.inr j) (p.2 j)))
        (fun p => f (Sum.elim p.1 p.2)) (fun p => g (Sum.elim p.1 p.2)) := by
  unfold finiteWeightedInner
  apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow I J S)
  intro z
  have hs : Sum.elim ((Equiv.sumArrowEquivProdArrow I J S z).1)
      ((Equiv.sumArrowEquivProdArrow I J S z).2) = z := by
    funext i
    cases i <;> rfl
  dsimp only
  rw [Fintype.prod_sum_type, hs]
  rfl

/-- Orthogonality on the first block removes every other Schmidt index. -/
theorem weighted_schmidt_component_inner {A B K : Type*}
    [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
    (u : A → ℝ) (v : B → ℝ) (F : A → B → ℂ)
    (a : K → A → ℂ) (b : K → B → ℂ) (c : K → ℝ)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0)
    (hf : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y))
    (j : K) (P : B → ℂ) :
    finiteWeightedInner (fun p : A × B => u p.1 * v p.2) (fun p => F p.1 p.2)
      (fun p => a j p.1 * P p.2) = (c j : ℂ) * finiteWeightedInner v (b j) P := by
  simp_rw [hf]
  rw [finiteWeightedInner_sum_left]
  simp_rw [finiteWeightedInner_rect_prod, ha]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

/-- With positive coordinate weights, the selected Schmidt component
has the exact overlap transport as well as the quantitative swap gain. -/
theorem high_swap_leading_overlap {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] [Subsingleton I]
    (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ) (hw : ∀ i x, 0 < w i x)
    (hn : wordL2Energy w f = 1) (hnear : (19:ℝ)/20 ≤ wordSwapEnergy w f f) :
    ∃ (c : ℝ) (a : (I → S) → ℂ) (b : (J → S) → ℂ),
      0 < c ∧ wordL2Energy (fun i => w (Sum.inl i)) a = 1 ∧
      wordL2Energy (fun j => w (Sum.inr j)) b = 1 ∧
      1 - 2*(1-wordSwapEnergy w f f) ≤ c^2 ∧ c^2 ≤ 1 ∧
      wordSwapEnergy w f f + (1-c^2)/2 ≤
        wordSwapEnergy (fun j => w (Sum.inr j)) b b ∧
      ∀ P : (J → S) → ℂ,
        finiteWeightedInner (fun z : I ⊕ J → S => ∏ i, w i (z i)) f
          (fun z => a (fun i => z (Sum.inl i)) * P (fun j => z (Sum.inr j))) =
        (c : ℂ) * finiteWeightedInner (fun y : J → S => ∏ j, w (Sum.inr j) (y j)) b P := by
  classical
  let u (x : I → S) := ∏ i, w (Sum.inl i) (x i)
  let v (y : J → S) := ∏ j, w (Sum.inr j) (y j)
  let F (x : I → S) (y : J → S) := f (Sum.elim x y)
  obtain ⟨eig,c,a,b,hc,ha,hb,hF,hcsq⟩ :=
    weightedSchmidt u v (fun x => Finset.prod_pos fun i _ => hw _ _)
      (fun y => Finset.prod_pos fun j _ => hw _ _) F
  have hf (z : I ⊕ J → S) : f z =
      ∑ k, (c k : ℂ) * a k (fun i => z (Sum.inl i)) * b k (fun j => z (Sum.inr j)) := by
    have hz : Sum.elim (fun i => z (Sum.inl i)) (fun j => z (Sum.inr j)) = z := by
      funext i
      cases i <;> rfl
    have H := hF (fun i => z (Sum.inl i)) (fun j => z (Sum.inr j))
    simpa only [F, hz, mul_assoc] using H
  have hr : ∑ k, c k ^ 2 = 1 := by
    rw [wordL2Energy_split] at hn
    exact hcsq.trans hn
  have hA (i j : {k : (I → S) // 0 < eig k}) :
      finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0 := by
    by_cases he : i = j <;> simpa [he] using ha i j
  have hB (i j : {k : (I → S) // 0 < eig k}) :
      finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0 := by
    by_cases he : i = j <;> simpa [he] using hb i j
  obtain ⟨j,hj,hj',hg⟩ := schmidt_select_for_near_unit_swap w f a b c
    (fun i x => (hw i x).le) hA hB hf hr hnear
  have hu : wordL2Energy (fun i => w (Sum.inl i)) (a j) = 1 := by
    have H := hA j j
    simp only [ite_true, finiteWeightedInner_self] at H
    exact_mod_cast H
  have hv : wordL2Energy (fun k => w (Sum.inr k)) (b j) = 1 := by
    have H := hB j j
    simp only [ite_true, finiteWeightedInner_self] at H
    exact_mod_cast H
  refine ⟨c j,a j,b j,hc j,hu,hv,hj,hj',hg,?_⟩
  intro P
  rw [wordInner_sum_blocks]
  exact weighted_schmidt_component_inner u v F a b c hA hF j P

end Green17
