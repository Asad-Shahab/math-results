module
public import Green17.PhaseRestrictionPersistence
public import Green17.ProductOverlapNested

/-! Exact witness persistence from any fixed parent restriction to a fixed
child, with the witness factors retained and outside letters composed. -/
public section
open scoped BigOperators
namespace Green17
open Classical
variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]

@[expose] noncomputable def phaseSliceScore (p : I → Prop) [DecidablePred p]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (a : {i : I // ¬p i} → S) : ℝ :=
  ‖finiteWeightedInner (fun x : {i : I // p i} → S => ∏ i, w i.val (x i))
    (maskSlice p f a) (wordProductTest (fun i : {i : I // p i} => P i.val))‖

omit [Fintype I] [Fintype S] in
theorem maskSlice_finite_eq (m : Finset I) (f : (I → S) → ℂ)
    (z : {i : I // i ∉ m} → S) :
    maskSlice (fun i => i ∈ m) f z = freezeOutside m f z := by
  funext x
  rfl

theorem phaseSliceScore_finite_eq (m : Finset I) (w : I → S → ℝ)
    (f : (I → S) → ℂ) (P : I → S → ℂ) (z : {i : I // i ∉ m} → S) :
    phaseSliceScore (fun i => i ∈ m) w f P z = phaseFreezeScore m w f P z := by
  unfold phaseSliceScore phaseFreezeScore
  rw [maskSlice_finite_eq]
  have he : Subtype.fintype (fun i : I => i ∈ m) = Finset.Subtype.fintype m := Subsingleton.elim _ _
  rw [he]
  unfold maskWeight
  rfl

theorem reindex_nested_phase_slice (p q : I → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ i, q i → p i) (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (a : {i : I // ¬p i} → S) (b : {i : {j // p j} // ¬q i.val} → S) :
    phaseSliceScore (fun i : {i // p i} => q i.val) (fun i => w i.val)
      (maskSlice p f a) (fun i => P i.val) b =
    phaseSliceScore q w f P (maskComposeOutside p q a b) := by
  unfold phaseSliceScore
  congr 1
  unfold finiteWeightedInner
  let E := maskKeepEquiv p q hpq
  refine Fintype.sum_equiv (wordReindex E) _ _ ?_
  intro x
  have hx := maskSlice_nested p q hpq f a b (wordReindex E x)
  change maskSlice (fun i : {j // p j} => q i.val) (maskSlice p f a) b
    ((wordReindex E).symm (wordReindex E x)) = _ at hx
  rw [Equiv.symm_apply_apply] at hx
  rw [hx]
  have hw : (∏ i, w i.val.val (x i)) =
      ∏ i : {i // q i}, w i.val (wordReindex E x i) := by
    symm
    refine Fintype.prod_equiv E.symm _ _ ?_
    intro i
    rfl
  have hP : wordProductTest (fun i : {i : {j // p j} // q i.val} => P i.val.val) x =
      wordProductTest (fun i : {i // q i} => P i.val) (wordReindex E x) := by
    unfold wordProductTest
    symm
    refine Fintype.prod_equiv E.symm _ _ ?_
    intro i
    rfl
  dsimp only
  rw [hw,hP]

theorem phaseSliceScore_congr_restrict (p q : I → Prop)
    [dp : DecidablePred p] [dq : DecidablePred q]
    (he : ∀ i, p i ↔ q i) (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (a : {i : I // ¬p i} → S) :
    phaseSliceScore p w f P a = phaseSliceScore q w f P
      (wordReindex (Equiv.subtypeEquivRight (fun i => not_congr (he i))) a) := by
  have heq : p = q := funext fun i => propext (he i)
  subst q
  have hd : dq = dp := Subsingleton.elim _ _
  subst dq
  rfl

/-- If a parent product test correlates, that same product test,
restricted to a child, still correlates on a positive conditional mass. -/
theorem nested_phase_persistence (m k : Finset I) (hkm : k ⊆ m)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (P : I → S → ℂ)
    (a : {i : I // i ∉ m} → S) (ε : ℝ)
    (hε : 0 ≤ ε) (hw : ∀ i v, 0 ≤ w i v) (hw1 : ∀ i, ∑ v, w i v = 1)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hP : ∀ i v, ‖P i v‖ = 1)
    (hcor : ε ≤ phaseSliceScore (fun i => i ∈ m) w f P a) :
    letI : Fintype ↥m := Subtype.fintype (fun i : I => i ∈ m)
    ε/2 ≤ ∑ b : {i : ↥m // i.val ∉ k} → S,
      if ε/2 ≤ phaseSliceScore (fun i => i ∈ k) w f P
        (maskComposeOutside (fun i => i ∈ m) (fun i => i ∈ k) a b)
      then ∏ i, w i.val.val (b i) else 0 := by
  let A := ↥m
  let : Fintype A := Subtype.fintype (fun i : I => i ∈ m)
  let k' : Finset A := Finset.univ.filter (fun i => i.val ∈ k)
  have hcor' : ε ≤ ‖finiteWeightedInner (fun x : A → S => ∏ i, w i.val (x i))
      (maskSlice (fun i => i ∈ m) f a) (wordProductTest (fun i : A => P i.val))‖ := by
    unfold phaseSliceScore at hcor
    exact hcor
  have hh := fixedMask_phaseOverlap_persistence k' (fun i : A => w i.val)
    (maskSlice (fun i => i ∈ m) f a) (fun i : A => P i.val) ε hε
    (fun i => hw i.val) (fun i => hw1 i.val) (fun x => hf _) (fun i => hP i.val) hcor'
  let hk (i : A) : i.val ∈ k ↔ i ∈ k' := by simp [k']
  let e : {i : A // i.val ∉ k} ≃ {i : A // i ∉ k'} :=
    Equiv.subtypeEquivRight (fun i => not_congr (hk i))
  apply hh.trans_eq
  refine Fintype.sum_equiv (wordReindex e).symm _ _ ?_
  intro b
  let b' := (wordReindex e).symm b
  have hb (i : {i : A // i.val ∉ k}) : b (e i) = b' i := rfl
  have hμ : outsideWeight k' (fun i : A => w i.val) b = ∏ i, w i.val.val (b' i) := by
    unfold outsideWeight
    exact Fintype.prod_equiv e.symm _ _ (fun i => rfl)
  have hn := reindex_nested_phase_slice (fun i => i ∈ m) (fun i => i ∈ k)
    (fun _ h => hkm h) w f P a b'
  have he := phaseSliceScore_congr_restrict (fun i : A => i.val ∈ k) (fun i : A => i ∈ k') hk
    (fun i : A => w i.val) (maskSlice (fun i => i ∈ m) f a) (fun i : A => P i.val) b'
  change _ = phaseSliceScore (fun i : A => i ∈ k') (fun i => w i.val)
    (maskSlice (fun i => i ∈ m) f a) (fun i => P i.val) (wordReindex e b') at he
  rw [show wordReindex e b' = b from (wordReindex e).apply_symm_apply b,
    phaseSliceScore_finite_eq] at he
  have he' : phaseFreezeScore k' (fun i : A => w i.val) (maskSlice (fun i => i ∈ m) f a)
    (fun i : A => P i.val) b = phaseSliceScore (fun i => i ∈ k) w f P
      (maskComposeOutside (fun i => i ∈ m) (fun i => i ∈ k) a b') := he.symm.trans hn
  by_cases h : ε/2 ≤ phaseSliceScore (fun i => i ∈ k) w f P
      (maskComposeOutside (fun i => i ∈ m) (fun i => i ∈ k) a b')
  · have h' := he'.symm ▸ h
    rw [ite_eq_left h',ite_eq_left h]
    exact hμ
  · have h' := he'.symm ▸ h
    rw [ite_eq_right h',ite_eq_right h]

#print axioms nested_phase_persistence
end Green17
