module
public import Green17.BlockProbeOverlap
public import Green17.BernoulliOverlapReindex

/-! The two orientations of the Schmidt extraction are treated
identically, with the complement subtype reindexed exactly. -/
public section
open scoped BigOperators
namespace Green17

theorem complement_blockOverlap {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) (p : ℝ) :
    (∑ a : {i : I // i ∉ mᶜ} → S, outsideWeight mᶜ w a *
      bernoulliMaskOverlapSq p (fun i : ↥(mᶜ) => w i.val) (sliceMask mᶜ a f)) =
    ∑ y : ↥m → S, maskWeight m w y *
      bernoulliMaskOverlapSq p (fun i : {i : I // i ∉ m} => w i.val)
        (fun x => f ((maskWords m).symm (y,x))) := by
  classical
  let eL : {i : I // i ∉ m} ≃ ↥(mᶜ) :=
    Equiv.subtypeEquivRight (fun i => Finset.mem_compl.symm)
  let eR : ↥m ≃ {i : I // i ∉ mᶜ} :=
    Equiv.subtypeEquivRight (fun i => by simp)
  symm
  apply Fintype.sum_equiv (wordReindex eR)
  intro y
  have hm : outsideWeight mᶜ w (wordReindex eR y) = maskWeight m w y :=
    wordReindex_prod eR (fun i => w i.val) y
  rw [hm]
  congr 1
  have he (x : ↥(mᶜ) → S) :
      sliceMask mᶜ (wordReindex eR y) f x =
      f ((maskWords m).symm (y,(wordReindex eL).symm x)) := by
    unfold sliceMask
    apply congrArg f
    funext i
    by_cases hi : i ∈ m
    · have h' : i ∉ mᶜ := by simpa using hi
      change (if h : i ∈ mᶜ then x ⟨i,h⟩ else (wordReindex eR y) ⟨i,h⟩) =
        (if h : i ∈ m then y ⟨i,h⟩ else (wordReindex eL).symm x ⟨i,h⟩)
      rw [dite_eq_right h',dite_eq_left hi]
      rfl
    · have h' : i ∈ mᶜ := by simpa using hi
      change (if h : i ∈ mᶜ then x ⟨i,h⟩ else (wordReindex eR y) ⟨i,h⟩) =
        (if h : i ∈ m then y ⟨i,h⟩ else (wordReindex eL).symm x ⟨i,h⟩)
      rw [dite_eq_left h',dite_eq_right hi]
      rfl
  rw [funext he]
  exact (bernoulliMaskOverlapSq_reindex eL (fun i => w i.val)
    (fun x => f ((maskWords m).symm (y,x))) p).symm

theorem blockProbe_bernoulli_overlap_left {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ)
    (H : ({i : I // i ∉ m} → S) → ℂ) (G : (↥m → S) → ℂ)
    (d : ℂ) (p : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hw : ∀ i x, 0 ≤ w i x) (h1 : ∀ i, ∑ x, w i x = 1)
    (hG : ∑ y, maskWeight m w y * ‖G y‖^2 = 1)
    (hcol : ∀ x, finiteWeightedInner (maskWeight m w)
      (fun y => f ((maskWords m).symm (y,x))) G = d*H x) :
    bernoulliMaskOverlapSq p (fun i : {i : I // i ∉ m} => w i.val) H * ‖d‖^2 ≤
      ∑ a, outsideWeight mᶜ w a *
        bernoulliMaskOverlapSq p (fun i : ↥(mᶜ) => w i.val) (sliceMask mᶜ a f) := by
  rw [complement_blockOverlap]
  exact blockProbe_bernoulli_overlap (maskWeight m w) (fun i : {i : I // i ∉ m} => w i.val)
    (fun y x => f ((maskWords m).symm (y,x))) H G d p hp hp₁
    (fun a => Finset.prod_nonneg fun i _ => hw i.val _) (fun i => hw i.val)
    (fun i => h1 i.val) hG hcol

end Green17
#print axioms Green17.complement_blockOverlap
#print axioms Green17.blockProbe_bernoulli_overlap_left
