module
public import Green17.PhysicalSliceRoleRead

public section
open MeasureTheory Matrix
open scoped BigOperators
namespace Green17.PhaseHaar

variable (N : ℕ → ℕ) {m i : ℕ}

@[expose] def physicalSiteSplit (hm : m ≤ N i) :
    Fin (N i) ≃ Fin m ⊕ physicalTailSites N m i where
  toFun s := if hs : s.val < m then .inl ⟨s.val,hs⟩ else .inr ⟨s,Nat.le_of_not_gt hs⟩
  invFun := Sum.elim (Fin.castLE hm) Subtype.val
  left_inv s := by
    by_cases hs : s.val < m
    · simp only [dite_eq_left hs,Sum.elim_inl]; exact Fin.ext rfl
    · simp only [dite_eq_right hs,Sum.elim_inr]
  right_inv := by
    intro a
    cases a with
    | inl a =>
      change (if hs : (Fin.castLE hm a).val < m then
          Sum.inl (⟨(Fin.castLE hm a).val,hs⟩ : Fin m)
        else Sum.inr (⟨Fin.castLE hm a,Nat.le_of_not_gt hs⟩ : physicalTailSites N m i)) = Sum.inl a
      have ha : (Fin.castLE hm a).val < m := a.isLt
      rw [dite_eq_left ha]
      exact congrArg Sum.inl (Fin.ext rfl)
    | inr b =>
      change (if hs : b.val.val < m then
          Sum.inl (⟨b.val.val,hs⟩ : Fin m)
        else Sum.inr (⟨b.val,Nat.le_of_not_gt hs⟩ : physicalTailSites N m i)) = Sum.inr b
      have hb : ¬b.val.val < m := Nat.not_lt_of_ge b.property
      rw [dite_eq_right hb]

@[expose] def physicalWordSpliceEquiv (hm : m ≤ N i) :
    ((Fin m → Fin 3) × (physicalTailSites N m i → Fin 3)) ≃ (Fin (N i) → Fin 3) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
    (Equiv.arrowCongr (physicalSiteSplit N hm).symm (Equiv.refl _))

theorem physicalWordSpliceEquiv_apply (hm : m ≤ N i)
    (h : Fin m → Fin 3) (t : physicalTailSites N m i → Fin 3) :
    physicalWordSpliceEquiv N hm (h,t) = physicalSplice N h t := by
  funext s
  change Sum.elim h t (physicalSiteSplit N hm s) = _
  by_cases hs : s.val < m <;> simp [physicalSiteSplit,physicalSplice,hs]

theorem physicalSplice_prod (hm : m ≤ N i) (f : Fin (N i) → Fin 3 → ℝ)
    (h : Fin m → Fin 3) (t : physicalTailSites N m i → Fin 3) :
    (∏ s, f s (physicalSplice N h t s)) =
      (∏ a, f (Fin.castLE hm a) (h a)) * (∏ b : physicalTailSites N m i, f b.val (t b)) := by
  calc
    _ = ∏ s : Fin m ⊕ physicalTailSites N m i,
        f ((physicalSiteSplit N hm).symm s) (Sum.elim h t s) := by
      apply Fintype.prod_equiv (physicalSiteSplit N hm)
      intro s
      rw [Equiv.symm_apply_apply]
      exact congrArg (f s) (congrFun (physicalWordSpliceEquiv_apply N hm h t).symm s)
    _ = _ := by rw [Fintype.prod_sum_type]; rfl

/-- Exact physical expansion on the selected prefix and its literal complement. -/
theorem physicalSplice_polynomial (hm : m ≤ N i)
    (c : ∀ i, (Fin (N i) → Fin 3) → ℝ) (f : Fin (N i) → Fin 3 → ℝ) :
    (∑ w, c i w * ∏ s, f s (w s)) =
      ∑ h : Fin m → Fin 3, (∏ a, f (Fin.castLE hm a) (h a)) *
        (∑ t : physicalTailSites N m i → Fin 3,
          physicalComplementSlice N c h i t * ∏ b : physicalTailSites N m i, f b.val (t b)) := by
  calc
    _ = ∑ p : (Fin m → Fin 3) × (physicalTailSites N m i → Fin 3),
      c i (physicalSplice N p.1 p.2) * ∏ s, f s (physicalSplice N p.1 p.2 s) := by
      apply Fintype.sum_equiv (physicalWordSpliceEquiv N hm).symm
      intro w
      obtain ⟨⟨h,t⟩,rfl⟩ := (physicalWordSpliceEquiv N hm).surjective w
      rw [Equiv.symm_apply_apply,physicalWordSpliceEquiv_apply]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [physicalSplice_prod N hm,physicalComplementSlice]
      ring

theorem physicalComplementMatrix_restrict (x : FullRoleSpace N i → ℝ)
    (b : LocalComplementSpace N m i) :
    ((physicalComplementMatrix N m i)ᵀ *ᵥ x) b = x (b.1.val,b.2) := by
  classical
  rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single (b.1.val,b.2)]
  · change (if (b.1.val,b.2) = (b.1.val,b.2) then (1:ℝ) else 0) * _ = _
    simp
  · intro s _ hs
    change (if s = (b.1.val,b.2) then (1:ℝ) else 0) * _ = _
    simp [hs]
  · simp

#print axioms physicalSplice_polynomial
#print axioms physicalComplementMatrix_restrict
end Green17.PhaseHaar
