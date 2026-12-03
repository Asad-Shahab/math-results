module
public import Green17.ProductOverlapRestriction

/-! Expected squared product overlaps for arbitrary finite coordinate
masks, independent of a chosen ordering of coordinates. -/
public section
open scoped BigOperators
namespace Green17

theorem wordProductOverlapSq_reindex {I J S : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype S] (e : I ≃ J)
    (w : I → S → ℝ) (f : (I → S) → ℂ) :
    wordProductOverlapSq (fun j => w (e.symm j)) (fun y => f ((wordReindex e).symm y)) =
      wordProductOverlapSq w f := by
  unfold wordProductOverlapSq
  congr 1
  ext r
  constructor
  · rintro ⟨q,hq,hr⟩
    let p (i : I) := q (e i)
    have hP : wordProductTest q = fun y => wordProductTest p ((wordReindex e).symm y) := by
      funext y
      unfold wordProductTest
      apply Fintype.prod_equiv e.symm
      intro j
      simp [p]
    rw [hP, finiteWeightedInner_wordReindex] at hr
    exact ⟨p, fun i => by simpa [p] using hq (e i), hr⟩
  · rintro ⟨p,hp,hr⟩
    let q (j : J) := p (e.symm j)
    have hP : wordProductTest q = fun y => wordProductTest p ((wordReindex e).symm y) := by
      funext y
      unfold wordProductTest
      apply Fintype.prod_equiv e.symm
      intro j
      simp [q]
    refine ⟨q, fun j => hp (e.symm j), ?_⟩
    rw [hP, finiteWeightedInner_wordReindex]
    exact hr

/-- Keep precisely the coordinates satisfying p; fix the others to z. -/
@[expose] def maskSlice {I S : Type*} (p : I → Prop) [DecidablePred p]
    (f : (I → S) → ℂ) (z : {i : I // ¬p i} → S) (x : {i : I // p i} → S) : ℂ :=
  f fun i => if h : p i then x ⟨i,h⟩ else z ⟨i,h⟩

theorem wordProductOverlapSq_le_maskSlice {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (p : I → Prop) [DecidablePred p]
    (w : I → S → ℝ) (f : (I → S) → ℂ)
    (hw : ∀ i a, 0 ≤ w i a) (h1 : ∀ i, ∑ a, w i a = 1) :
    wordProductOverlapSq w f ≤
      ∑ z : {i : I // ¬p i} → S, (∏ i, w i.1 (z i)) *
        wordProductOverlapSq (fun i : {i : I // p i} => w i.1) (maskSlice p f z) := by
  let e := Equiv.sumCompl (fun i : I => ¬p i)
  let d : {i : I // ¬¬p i} ≃ {i : I // p i} :=
    Equiv.subtypeEquivRight (fun i => not_not)
  let E : {i : I // ¬p i} ⊕ {i : I // p i} ≃ I :=
    (Equiv.sumCongr (Equiv.refl _) d.symm).trans e
  let W (i : {i : I // ¬p i} ⊕ {i : I // p i}) := w (E i)
  let F (y : ({i : I // ¬p i} ⊕ {i : I // p i}) → S) := f (wordReindex E y)
  have H := wordProductOverlapSq_le_freeze_left W F
    (fun i a => hw (E i) a) (fun i => h1 (E i))
  have hR : wordProductOverlapSq W F = wordProductOverlapSq w f := by
    have hRI (y : ({i : I // ¬p i} ⊕ {i : I // p i}) → S) :
        (wordReindex E.symm).symm y = wordReindex E y := by
      funext i
      rfl
    simpa only [W, F, hRI, Equiv.symm_symm] using wordProductOverlapSq_reindex E.symm w f
  rw [hR] at H
  have hL (i : {i : I // ¬p i}) : E (Sum.inl i) = i.1 := by simp [E, e]
  have hP (i : {i : I // p i}) : E (Sum.inr i) = i.1 := by simp [E, e, d]
  have hslice (z : {i : I // ¬p i} → S) : restrictSumLeft F z = maskSlice p f z := by
    funext x
    unfold maskSlice restrictSumLeft F
    congr 1
    funext i
    by_cases hi : p i
    · have h : E.symm i = Sum.inr ⟨i,hi⟩ := by
        apply E.injective
        rw [Equiv.apply_symm_apply, hP]
      simp [h, hi]
    · have h : E.symm i = Sum.inl ⟨i,hi⟩ := by
        apply E.injective
        rw [Equiv.apply_symm_apply, hL]
      simp [h, hi]
  simpa only [W,hL,hP,hslice] using H

end Green17
#print axioms Green17.wordProductOverlapSq_reindex
#print axioms Green17.wordProductOverlapSq_le_maskSlice
