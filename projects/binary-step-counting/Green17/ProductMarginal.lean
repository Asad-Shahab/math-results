module
public import Green17.TernaryPathMasses

/-! Taking a role marginal commutes with the finite independent product. -/
public section
open scoped BigOperators
namespace Green17

/-- Exact computation of the pushforward of a product of weighted words. -/
theorem product_word_role_marginal {I A B : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [Fintype B] [DecidableEq B]
    (w : I → A → ℝ) (role : A → B) (F : (I → B) → ℝ) :
    (∑ x : I → A, (∏ i, w i (x i)) * F (fun i => role (x i))) =
      ∑ y : I → B, (∏ i, ∑ a : A, if role a = y i then w i a else 0) * F y := by
  classical
  let g (i : I) (a : A) (b : B) := if role a = b then w i a else 0
  calc
    _ = ∑ x : I → A, ∑ y : I → B, (∏ i, g i (x i) (y i)) * F y := by
      apply Finset.sum_congr rfl
      intro x _
      symm
      rw [Finset.sum_eq_single (fun i => role (x i))]
      · simp [g]
      · intro y _ hy
        obtain ⟨i,hi⟩ : ∃ i, role (x i) ≠ y i := by
          by_contra h
          push Not at h
          exact hy (funext fun i => (h i).symm)
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (show g i (x i) (y i) = 0 by simp [g,hi]), zero_mul]
      · exact fun h => (h (Finset.mem_univ _)).elim
    _ = ∑ y : I → B, ∑ x : I → A, (∏ i, g i (x i) (y i)) * F y := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.sum_mul, ← Fintype.prod_sum (fun i a => g i a (y i))]


theorem residual_first_role_indicator (α : ℝ) (u : SymmetricPathAtom → ℝ) (hα : α < 1)
    (hk : ∀ s, ternaryPathMassThree s = α * symmetricAtomMass s + (1-α) * u s)
    (a : Sym3) :
    (∑ s : SymmetricPathAtom, if s.1 = a then u s else 0) = 1/3 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp only [ite_true, Fintype.sum_prod_type]
    simpa only [Fintype.sum_prod_type] using residual_first_uniform α u hα hk a
  · intro b _ hb
    simp [hb]
  · simp

/-- Repack atoms with the last outer label first. -/
@[expose] def promoteLast : SymmetricPathAtom ≃
    Sym3 × (Sym3 × Sym3 × (Triple Sym3 × Triple Sym3)) where
  toFun s := (s.2.2.1,s.2.1,s.1,s.2.2.2)
  invFun s := (s.2.2.1,s.2.1,s.1,s.2.2.2)

theorem residual_last_role_indicator (α : ℝ) (u : SymmetricPathAtom → ℝ) (hα : α < 1)
    (hk : ∀ s, ternaryPathMassThree s = α * symmetricAtomMass s + (1-α) * u s)
    (b : Sym3) :
    (∑ s : SymmetricPathAtom, if s.2.2.1 = b then u s else 0) = 1/3 := by
  calc
    _ = ∑ s : Sym3 × (Sym3 × Sym3 × (Triple Sym3 × Triple Sym3)),
          if s.1 = b then u (promoteLast.symm s) else 0 := by
      apply Fintype.sum_equiv promoteLast
      intro s
      rw [Equiv.symm_apply_apply]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
      · simp only [ite_true, Fintype.sum_prod_type, promoteLast, Equiv.symm_mk,
          Equiv.coe_fn_mk]
        simpa only [Fintype.sum_prod_type] using residual_last_uniform α u hα hk b
      · intro a _ ha
        simp [ha]
      · simp


/-- Freeze a word of labels on the complement of the mask. -/
@[expose] def freezeOutside {I S : Type*} [DecidableEq I] (m : Finset I) (f : (I → S) → ℂ)
    (y : {i : I // i ∉ m} → S) (x : ↥m → S) : ℂ :=
  f ((maskWords m).symm (x,y))

/-- Keep a Bernoulli-`α` subset and freeze the other labels independently
with the uniform ternary law. The value is the mean pure swap energy. -/
@[expose] noncomputable def uniformRestrictionSwapMean {I : Type*} [Fintype I] [DecidableEq I]
    (α : ℝ) (f : (I → Sym3) → ℂ) : ℝ :=
  ∑ m : Finset I, mixtureMaskMass α m *
    ∑ y : {i : I // i ∉ m} → Sym3, outsideWeight m symUniform y *
      wordSwapEnergy symUniform (freezeOutside m f y) (freezeOutside m f y)

theorem mixture_role_swap_mean_eq {I : Type*} [Fintype I] [DecidableEq I]
    (α : ℝ) (u : SymmetricPathAtom → ℝ) (role : SymmetricPathAtom → Sym3)
    (hmarg : ∀ a, (∑ s : SymmetricPathAtom, if role s = a then u s else 0) = 1/3)
    (f : (I → Sym3) → ℂ) :
    (∑ b : MixtureIndex I SymmetricPathAtom,
      mixtureIndexMass α u b * wordSwapEnergy symUniform (restrictRole b role f) (restrictRole b role f)) =
      uniformRestrictionSwapMean α f := by
  unfold uniformRestrictionSwapMean
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro m _
  simp only [mixtureIndexMass, mul_assoc, ← Finset.mul_sum]
  congr 1
  let F (p : {i : I // i ∉ m} → Sym3) :=
    wordSwapEnergy symUniform (freezeOutside m f p) (freezeOutside m f p)
  have hrole (y : {i : I // i ∉ m} → SymmetricPathAtom) :
      restrictRole ⟨m,y⟩ role f = freezeOutside m f (fun i => role (y i)) := rfl
  simp_rw [hrole]
  change (∑ y : {i : I // i ∉ m} → SymmetricPathAtom,
    (∏ i, u (y i)) * F (fun i => role (y i))) =
      ∑ y, (outsideWeight m symUniform y) * F y
  rw [product_word_role_marginal]
  simp only [hmarg, outsideWeight, symUniform]

/-- The post-path ternary correlation is bounded by the standard uniform
random restriction swap mean, with no residual law in the result. -/
theorem concrete_ternary_postpath_correlation_bound :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I]
        (f : (I → Sym3) → ℂ) (g h : (I → Triple Sym3) → ℂ),
      (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖g x‖ ≤ 1) → (∀ x, ‖h x‖ ≤ 1) →
      ‖∑ x : I → SymmetricPathAtom, (∏ i, (ternaryPathMassThree (x i) : ℂ)) *
        ((f (outerWordPair x).1 * f (outerWordPair x).2) *
          (star (f (fun i => roleMiddle (x i))) *
            g (fun i => roleEndY (x i)) * h (fun i => roleEndZ (x i))))‖ ^ 4 ≤
      uniformRestrictionSwapMean α f ^ 2 := by
  obtain ⟨α,u,hα,hα',hu,hu',hk⟩ := concrete_third_path_mixture
  refine ⟨α,hα,hα',?_⟩
  intro I _ _ f g h hf hg hh
  have H := ternary_role_correlation_fourth_le u ternaryPathMassThree α hk hα.le hα'.le hu hu'
    f g h hf hg hh
  rw [mixture_role_swap_mean_eq α u Prod.fst (residual_first_role_indicator α u hα' hk) f,
    mixture_role_swap_mean_eq α u (fun s => s.2.2.1) (residual_last_role_indicator α u hα' hk) f] at H
  simpa only [pow_two] using H

end Green17
