module
public import Green17.ColoredConditionalOverlap
public import Green17.SchmidtProbeFreezeBridge

/-! Integrate the exact pointwise Schmidt-probe bound over all further
Bernoulli restrictions of the continuing block. -/
public section
open scoped BigOperators
namespace Green17

theorem blockProbe_bernoulli_overlap {A J S : Type*}
    [Fintype A] [Fintype J] [DecidableEq J] [Fintype S]
    (u : A → ℝ) (v : J → S → ℝ) (F : A → (J → S) → ℂ) (H : (J → S) → ℂ)
    (G : A → ℂ) (d : ℂ) (p : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ i a, 0 ≤ v i a) (h1 : ∀ i, ∑ a, v i a = 1)
    (hG : ∑ x, u x*‖G x‖^2 = 1)
    (hcol : ∀ y, finiteWeightedInner u (fun x => F x y) G = d*H y) :
    bernoulliMaskOverlapSq p v H * ‖d‖^2 ≤
      ∑ x, u x * bernoulliMaskOverlapSq p v (F x) := by
  simp_rw [bernoulliMaskOverlapSq_eq_restrictionSum]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro r _
  let O (f : (J → S) → ℂ) := wordProductOverlapSq
    (fun i : {i : J // r.1 i = true} => v i.val) (maskSlice (fun i => r.1 i = true) f r.2)
  let m := bernoulliRestrictionMass p v r
  have h := mul_le_mul_of_nonneg_left
    (boostedFactor_freeze_slice u v F H G d hu hv h1 hG hcol (fun i => r.1 i = true) r.2)
    (bernoulliRestrictionMass_nonneg p hp hp₁ v hv r)
  change m*(O H*‖d‖^2) ≤ m*∑ x, u x*O (F x) at h
  change (m*O H)*‖d‖^2 ≤ ∑ x, u x*(m*O (F x))
  rw [Finset.mul_sum] at h
  rw [mul_assoc]
  refine h.trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem blockProbe_bernoulli_overlap_right {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ)
    (H : (↥m → S) → ℂ) (G : ({i : I // i ∉ m} → S) → ℂ)
    (d : ℂ) (p : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hw : ∀ i x, 0 ≤ w i x) (h1 : ∀ i, ∑ x, w i x = 1)
    (hG : ∑ a, outsideWeight m w a * ‖G a‖^2 = 1)
    (hcol : ∀ b, finiteWeightedInner (outsideWeight m w)
      (fun a => f ((maskWords m).symm (b,a))) G = d*H b) :
    bernoulliMaskOverlapSq p (fun i : ↥m => w i.val) H * ‖d‖^2 ≤
      ∑ a, outsideWeight m w a *
        bernoulliMaskOverlapSq p (fun i : ↥m => w i.val) (sliceMask m a f) :=
  blockProbe_bernoulli_overlap (outsideWeight m w) (fun i : ↥m => w i.val)
    (fun a => sliceMask m a f) H G d p hp hp₁
    (fun a => Finset.prod_nonneg fun i _ => hw i.val _) (fun i => hw i.val)
    (fun i => h1 i.val) hG hcol

end Green17
#print axioms Green17.blockProbe_bernoulli_overlap
#print axioms Green17.blockProbe_bernoulli_overlap_right
