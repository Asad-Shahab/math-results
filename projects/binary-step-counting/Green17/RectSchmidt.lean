module
public import Green17.RestrictionEnergy

/-! A rectangular box is the sum of the fourth powers of its Schmidt
coefficients. This is the input to BKLM VI §5's rank-one peel. -/
public section
open scoped BigOperators
namespace Green17

theorem finiteWeightedInner_star_both {A : Type*} [Fintype A]
    (w : A → ℝ) (f g : A → ℂ) :
    finiteWeightedInner w (fun x => star (f x)) (fun x => star (g x)) =
      star (finiteWeightedInner w f g) := by
  unfold finiteWeightedInner
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro a _
  have H : star (w a : ℂ) = (w a : ℂ) := Complex.conj_ofReal _
  simp only [star_mul, star_star, H]
  ring

/-- The row Gram matrix of a Schmidt expansion has squared spectral
coefficients. -/
theorem rectGram_schmidt {A B K : Type*} [Fintype B] [Fintype K] [DecidableEq K]
    (v : B → ℝ) (F : A → B → ℂ) (a : K → A → ℂ) (b : K → B → ℂ) (c : K → ℝ)
    (hb : ∀ i j, finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0)
    (hF : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y)) (x x' : A) :
    rectGram v F F x x' = ∑ i, (((c i)^2 : ℝ) : ℂ) * (a i x * star (a i x')) := by
  change finiteWeightedInner v (F x) (F x') = _
  have H (z : A) : F z = fun y => ∑ i, ((c i : ℂ) * a i z) * b i y := by
    funext y
    simpa only [mul_assoc] using hF z y
  rw [H x,H x',finiteWeightedInner_sum_mul]
  simp_rw [hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · have hc : star (c i : ℂ) = (c i : ℂ) := Complex.conj_ofReal _
    simp only [ite_true, mul_one, star_mul, hc, Complex.ofReal_pow]
    ring
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem rectEnergy_schmidt {A B K : Type*} [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
    (u : A → ℝ) (v : B → ℝ) (F : A → B → ℂ) (a : K → A → ℂ) (b : K → B → ℂ) (c : K → ℝ)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0)
    (hF : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y)) :
    rectEnergy u v F F = ∑ i, c i ^ 4 := by
  let W (x : A × A) := u x.1 * u x.2
  let P (i : K) (x : A × A) := a i x.1 * star (a i x.2)
  have hP (i j : K) : finiteWeightedInner W (P i) (P j) = if i = j then 1 else 0 := by
    dsimp only [W,P]
    rw [finiteWeightedInner_prod u (a i) (fun x => star (a i x)) (a j) (fun x => star (a j x)),
      finiteWeightedInner_star_both,ha]
    by_cases h : i = j <;> simp [h]
  unfold rectEnergy
  simp_rw [rectGram_schmidt v F a b c hb hF]
  calc
    _ = ∑ x : A × A, W x * ‖∑ i, ((c i^2 : ℝ) : ℂ) * P i x‖ ^ 2 := by
      simp only [Fintype.sum_prod_type, W, P]
    _ = ∑ i, ‖((c i^2 : ℝ) : ℂ)‖ ^ 2 := weighted_orthonormal_sum_norm_sq _ _ _ hP
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (c i)),← pow_mul]

/-- Removing one normalized Schmidt pair removes exactly its squared coefficient
from the weighted squared norm of the residual. -/
theorem rect_schmidt_peel_energy {A B K : Type*} [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
    (u : A → ℝ) (v : B → ℝ) (F : A → B → ℂ) (a : K → A → ℂ) (b : K → B → ℂ) (c : K → ℝ)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0)
    (hF : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y)) (j : K) :
    (∑ x : A, ∑ y : B,
      u x * v y * ‖F x y - (c j : ℂ) * (a j x * b j y)‖ ^ 2)
        = (∑ i, c i ^ 2) - c j ^ 2 := by
  let W (x : A × B) := u x.1 * v x.2
  let P (i : K) (x : A × B) := a i x.1 * b i x.2
  let d (i : K) : ℂ := if i = j then 0 else c i
  have hP (i k : K) : finiteWeightedInner W (P i) (P k) = if i = k then 1 else 0 := by
    dsimp only [W,P]
    rw [finiteWeightedInner_rect_prod,ha,hb]
    by_cases h : i = k <;> simp [h]
  have he (x : A) (y : B) : F x y - (c j : ℂ) * (a j x * b j y) =
      ∑ i, d i * (a i x * b i y) := by
    rw [hF, ← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    simp only [d,ite_true,zero_mul,add_zero,add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro i hi
    simp [(Finset.mem_erase.mp hi).1]
  simp_rw [he]
  calc
    _ = ∑ x : A × B, W x * ‖∑ i, d i * P i x‖^2 := by simp only [Fintype.sum_prod_type,W,P]
    _ = ∑ i, ‖d i‖ ^ 2 := weighted_orthonormal_sum_norm_sq _ _ _ hP
    _ = _ := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      simp only [d,ite_true,norm_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero,
        add_sub_cancel_right]
      apply Finset.sum_congr rfl
      intro i hi
      simp [(Finset.mem_erase.mp hi).1,Complex.norm_real,Real.norm_eq_abs,sq_abs]


@[expose] noncomputable def rectL2Energy {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (F : A → B → ℂ) : ℝ :=
  ∑ x : A, ∑ y : B, u x * v y * ‖F x y‖ ^ 2

theorem rectEnergy_le_L2_sq_of_positive_weights {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (hu : ∀ a, 0 < u a) (hv : ∀ b, 0 < v b) (F : A → B → ℂ) :
    rectEnergy u v F F ≤ rectL2Energy u v F ^ 2 := by
  classical
  obtain ⟨eig,c,a,b,_,ha,hb,hF,hc⟩ := weightedSchmidt u v hu hv F
  have hA (i j : {k : A // 0 < eig k}) :
      finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0 := by
    by_cases h : i = j <;> simpa [h] using ha i j
  have hB (i j : {k : A // 0 < eig k}) :
      finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0 := by
    by_cases h : i = j <;> simpa [h] using hb i j
  rw [rectEnergy_schmidt u v F a b c hA hB hF]
  change (∑ i, c i^2) = rectL2Energy u v F at hc
  rw [← hc, pow_two, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ = c i^2 * c i^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i)) (sq_nonneg (c i))

/-- Peel off a normalized rank-one pair with squared coefficient at least
the rectangular box energy divided by the total squared norm. -/
theorem rectSchmidt_peel {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (hu : ∀ a, 0 < u a) (hv : ∀ b, 0 < v b)
    (F : A → B → ℂ) (hF₀ : 0 < rectL2Energy u v F) :
    ∃ (c : ℝ) (a : A → ℂ) (b : B → ℂ),
      0 < c ∧ (∑ x, u x * ‖a x‖ ^ 2) = 1 ∧ (∑ y, v y * ‖b y‖ ^ 2) = 1 ∧
      rectEnergy u v F F / rectL2Energy u v F ≤ c^2 ∧
      rectL2Energy u v (fun x y => F x y - (c : ℂ) * (a x * b y)) =
        rectL2Energy u v F - c^2 := by
  classical
  obtain ⟨eig,c,a,b,hc₀,ha,hb,hF,hc⟩ := weightedSchmidt u v hu hv F
  let K := {x : A // 0 < eig x}
  have hk : Nonempty K := by
    rcases isEmpty_or_nonempty K with h | h
    · let _ := h
      have hz : (∑ j : K, c j^2) = 0 := Finset.sum_of_isEmpty _
      change (∑ j : K, c j^2) = rectL2Energy u v F at hc
      rw [hz] at hc
      exact False.elim ((ne_of_gt hF₀) hc.symm)
    · exact h
  have hA (i j : K) : finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0 := by
    by_cases h : i = j <;> simpa [h] using ha i j
  have hB (i j : K) : finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0 := by
    by_cases h : i = j <;> simpa [h] using hb i j
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset K) (fun j => c j^2) Finset.univ_nonempty
  refine ⟨c j,a j,b j,hc₀ j,?_,?_,?_,?_⟩
  · have h := hA j j
    simp only [ite_true, finiteWeightedInner_self] at h
    exact_mod_cast h
  · have h := hB j j
    simp only [ite_true, finiteWeightedInner_self] at h
    exact_mod_cast h
  · apply (div_le_iff₀ hF₀).2
    have hc' : (∑ i, c i^2) = rectL2Energy u v F := hc
    rw [rectEnergy_schmidt u v F a b c hA hB hF, ← hc', Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    calc
      _ = c i^2*c i^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hj i (Finset.mem_univ i)) (sq_nonneg (c i))
  · unfold rectL2Energy
    rw [rect_schmidt_peel_energy u v F a b c hA hB hF j, hc]

end Green17
