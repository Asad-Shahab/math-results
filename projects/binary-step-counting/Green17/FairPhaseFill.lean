module
public import Green17.GaussianFrequency
public import Mathlib.Tactic.Positivity

/-! Fair signs on vanishing coordinate phases do not lower the optimum correlation. -/
public section
open scoped BigOperators
namespace Green17

@[expose] noncomputable def phaseProductTest {I S : Type*} [Fintype I] [Fintype S]
    [DecidableEq I] (c : (I → S) → ℂ) (g : I → S → ℂ) : ℂ :=
  ∑ x, c x * ∏ i, g i (x i)

private noncomputable def fillOne {I S : Type*} [DecidableEq (I × S)]
    (g : I → S → ℂ) (z : I × S) (v : ℂ) (i : I) (a : S) : ℂ :=
  if (i,a) = z then v else g i a

private theorem prod_fill_midpoint {I S : Type*} [Fintype I] [DecidableEq I] [DecidableEq S]
    (g : I → S → ℂ) (z : I × S) (hg : g z.1 z.2 = 0) (x : I → S) :
    ((∏ i, fillOne g z 1 i (x i)) + (∏ i, fillOne g z (-1) i (x i))) / 2 =
      ∏ i, g i (x i) := by
  by_cases h : x z.1 = z.2
  · have hrest (v : ℂ) : (∏ i ∈ Finset.univ.erase z.1, fillOne g z v i (x i)) =
        ∏ i ∈ Finset.univ.erase z.1, g i (x i) := by
      apply Finset.prod_congr rfl
      intro i hi
      have he : (i, x i) ≠ z := fun he =>
        (Finset.ne_of_mem_erase hi) (congrArg Prod.fst he)
      exact ite_eq_right he
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z.1),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ z.1),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ z.1)]
    simp only [hrest]
    simp [fillOne,h,hg]
  · have hg' (v : ℂ) : (∏ i, fillOne g z v i (x i)) = ∏ i, g i (x i) := by
      apply Finset.prod_congr rfl
      intro i _
      have he : (i,x i) ≠ z := by
        intro he
        have h₁ : i = z.1 := congrArg Prod.fst he
        have h₂ : x i = z.2 := congrArg Prod.snd he
        exact h (h₁ ▸ h₂)
      exact ite_eq_right he
    rw [hg',hg']
    ring

private theorem phaseProductTest_fill_midpoint {I S : Type*} [Fintype I] [Fintype S]
    [DecidableEq I] [DecidableEq S] (c : (I → S) → ℂ) (g : I → S → ℂ)
    (z : I × S) (hg : g z.1 z.2 = 0) :
    phaseProductTest c g =
      (phaseProductTest c (fillOne g z 1) + phaseProductTest c (fillOne g z (-1)))/2 := by
  unfold phaseProductTest
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [← prod_fill_midpoint g z hg x]
  ring

/-- A family of coordinate factors of modulus zero or one can be completed
to unit modulus without losing the norm of the product correlation. -/
theorem phaseProductTest_fill_zeros {I S : Type*} [Fintype I] [Fintype S]
    [DecidableEq I] (c : (I → S) → ℂ) (g : I → S → ℂ)
    (hg : ∀ i a, g i a = 0 ∨ ‖g i a‖ = 1) :
    ∃ q : I → S → ℂ, (∀ i a, ‖q i a‖ = 1) ∧
      (∀ i a, g i a ≠ 0 → q i a = g i a) ∧ ‖phaseProductTest c g‖ ≤ ‖phaseProductTest c q‖ := by
  classical
  have go (s : Finset (I × S)) (g : I → S → ℂ)
      (hg : ∀ i a, g i a = 0 ∨ ‖g i a‖ = 1)
      (hzero : ∀ i a, g i a = 0 → (i,a) ∈ s) :
      ∃ q : I → S → ℂ, (∀ i a, ‖q i a‖ = 1) ∧
        (∀ i a, g i a ≠ 0 → q i a = g i a) ∧ ‖phaseProductTest c g‖ ≤ ‖phaseProductTest c q‖ := by
    induction s using Finset.induction_on generalizing g with
    | empty =>
      exact ⟨g, fun i a => (hg i a).resolve_left (fun h => Finset.notMem_empty _ (hzero i a h)),
        fun _ _ _ => rfl, le_rfl⟩
    | insert z s hz ih =>
      by_cases hgz : g z.1 z.2 = 0
      · have hchoose : ∃ v : ℂ, ‖v‖ = 1 ∧
            ‖phaseProductTest c g‖ ≤ ‖phaseProductTest c (fillOne g z v)‖ := by
          let P := phaseProductTest c (fillOne g z 1)
          let N := phaseProductTest c (fillOne g z (-1))
          have hm : ‖phaseProductTest c g‖ ≤ (‖P‖+‖N‖)/2 := by
            rw [phaseProductTest_fill_midpoint c g z hgz]
            change ‖(P+N)/2‖ ≤ _
            rw [norm_div]
            simpa using (div_le_div_of_nonneg_right (norm_add_le P N) (by norm_num : 0 ≤ (2:ℝ)))
          rcases le_total ‖P‖ ‖N‖ with h | h
          · refine ⟨-1, by simp, hm.trans ?_⟩
            change (‖P‖+‖N‖)/2 ≤ ‖N‖
            linarith
          · refine ⟨1, by simp, hm.trans ?_⟩
            change (‖P‖+‖N‖)/2 ≤ ‖P‖
            linarith
        obtain ⟨v,hv,hvle⟩ := hchoose
        have hv0 : v ≠ 0 := by intro h; simp [h] at hv
        have hstay (i : I) (a : S) (h : g i a ≠ 0) : fillOne g z v i a = g i a := by
          have h' : (i,a) ≠ z := by
            intro h'
            have h₁ : i = z.1 := congrArg Prod.fst h'
            have h₂ : a = z.2 := congrArg Prod.snd h'
            subst i; subst a
            exact h hgz
          exact ite_eq_right h'
        have hv_valid (i : I) (a : S) : fillOne g z v i a = 0 ∨ ‖fillOne g z v i a‖ = 1 := by
          unfold fillOne
          split <;> first | exact Or.inr hv | exact hg i a
        have hv_zero (i : I) (a : S) (h : fillOne g z v i a = 0) : (i,a) ∈ s := by
          unfold fillOne at h
          split at h
          · exact (hv0 h).elim
          · rename_i h'
            exact (Finset.mem_insert.mp (hzero i a h)).resolve_left h'
        obtain ⟨q,hq,hqeq,hqle⟩ := ih (fillOne g z v) hv_valid hv_zero
        exact ⟨q,hq,fun i a h => (hqeq i a (by rwa [hstay i a h])).trans (hstay i a h),
          hvle.trans hqle⟩
      · apply ih g hg
        intro i a ha
        apply (Finset.mem_insert.mp (hzero i a ha)).resolve_left
        intro h
        have h₁ : i = z.1 := congrArg Prod.fst h
        have h₂ : a = z.2 := congrArg Prod.snd h
        subst i; subst a
        exact hgz ha
  exact go Finset.univ g hg (fun _ _ _ => Finset.mem_univ _)

end Green17

#print axioms Green17.phaseProductTest_fill_zeros
