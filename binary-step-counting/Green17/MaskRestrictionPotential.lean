module
public import Green17.OptimalWordRank
public import Green17.WordRestrictionPotential

/-! The restriction potential lemma on a literal surviving submask. -/
public section
open scoped BigOperators
namespace Green17

@[expose] def outsideInsideEquiv {I : Type*} [DecidableEq I] (m : Finset I) :
    ({i : I // i ∉ m} ⊕ ↥m) ≃ I :=
  (Equiv.sumComm _ _).trans (Equiv.sumCompl (fun i => i ∈ m))

@[simp] theorem outsideInsideEquiv_inl {I : Type*} [DecidableEq I] (m : Finset I)
    (i : {i : I // i ∉ m}) : outsideInsideEquiv m (Sum.inl i) = i.1 := rfl

@[simp] theorem outsideInsideEquiv_inr {I : Type*} [DecidableEq I] (m : Finset I)
    (i : ↥m) : outsideInsideEquiv m (Sum.inr i) = i.1 := rfl

theorem wordReindex_outsideInside {I S : Type*} [DecidableEq I] (m : Finset I)
    (z : {i : I // i ∉ m} → S) (x : ↥m → S) :
    wordReindex (outsideInsideEquiv m) (Sum.elim z x) = (maskWords m).symm (x,z) := by
  let e := outsideInsideEquiv m
  funext i
  by_cases h : i ∈ m
  · have he : (outsideInsideEquiv m).symm i = Sum.inr ⟨i,h⟩ := e.symm_apply_eq.mpr rfl
    simp only [wordReindex_apply,maskWords,Equiv.symm_mk,Equiv.coe_fn_mk,he,h,dite_true,Sum.elim_inr]
  · have he : (outsideInsideEquiv m).symm i = Sum.inl ⟨i,h⟩ := e.symm_apply_eq.mpr rfl
    simp only [wordReindex_apply,maskWords,Equiv.symm_mk,Equiv.coe_fn_mk,he,h,dite_false,Sum.elim_inl]

/-- Submask formulation, keeping the exact distribution of frozen words. -/
theorem mask_restriction_potential_mass {I S : Type} [Fintype I] [Fintype S] [DecidableEq I]
    (m : Finset I) (w : I → S → ℝ) (f g : (I → S) → ℂ) (C δ B : ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (hC : 0 < C) (hδ : 0 < δ) (hB : 0 < B) (hf : ∀ x, ‖f x‖ ≤ B)
    (hfE : 0 < wordL2Energy w f) :
    let v : ↥m → S → ℝ := fun i => w i.1
    let E := wordL2Energy w f
    let G := wordL2Energy w g
    let e (z : {i : I // i ∉ m} → S) := wordL2Energy v (sliceMask m z f)
    let d (z : {i : I // i ∉ m} → S) := wordL2Energy v (sliceMask m z g)
    let s (z : {i : I // i ∉ m} → S) :=
      √(wordSwapEnergy v (sliceMask m z f) (sliceMask m z f))
    let Φ := (C*√(wordSwapEnergy w f f)-G)/E
    let K := C+2*δ+G/E
    δ*E/(K*B^2) ≤ ∑ z, if Φ-2*δ ≤ (C*s z-d z)/e z ∧ δ*E/K ≤ e z
      then outsideWeight m w z else 0 := by
  classical
  let e := outsideInsideEquiv m
  let W (i : {i : I // i ∉ m} ⊕ ↥m) := w (e i)
  let F (h : (I → S) → ℂ) (x : ({i : I // i ∉ m} ⊕ ↥m) → S) := h (wordReindex e x)
  have hRi (x : ({i : I // i ∉ m} ⊕ ↥m) → S) :
      (wordReindex e.symm).symm x = wordReindex e x := by funext i; rfl
  have hL (h : (I → S) → ℂ) : wordL2Energy W (F h) = wordL2Energy w h := by
    simpa only [W,F,hRi,Equiv.symm_symm] using wordL2Energy_reindex e.symm w h
  have hS : wordSwapEnergy W (F f) (F f) = wordSwapEnergy w f f := by
    simpa only [W,F,hRi,Equiv.symm_symm] using wordSwapEnergy_reindex e.symm w f f
  have hRestr (h : (I → S) → ℂ) (z : {i : I // i ∉ m} → S) :
      restrictSumLeft (F h) z = sliceMask m z h := by
    funext x
    simp only [restrictSumLeft,F,e,wordReindex_outsideInside,sliceMask]
  have H := word_restriction_potential_mass W (F f) (F g) C δ B
    (fun i a => hw (e i) a) (fun i => hw₁ (e i)) hC hδ hB
    (fun x => hf (wordReindex e x)) (by rwa [hL])
  dsimp only at H ⊢
  simp_rw [hL, hS, hRestr] at H
  simp only [W,e,outsideInsideEquiv_inl,outsideInsideEquiv_inr,outsideWeight] at H ⊢
  refine H.trans_eq ?_
  apply Finset.sum_congr rfl
  intro z _
  split <;> simp_all

end Green17
