module
public import Green17.BernoulliOverlapEvent
public import Green17.SwapUnitNormalization

/-! Unitary normalization and the near-maximal base of the Bernoulli
squared-overlap inverse theorem. -/
public section
open scoped BigOperators
namespace Green17
open Classical

theorem wordProductOverlapSq_scale_le {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (c : ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (h1 : ∀ i, ∑ x, w i x = 1) :
    wordProductOverlapSq w (fun x => (c:ℂ)*f x) ≤ c^2*wordProductOverlapSq w f := by
  unfold wordProductOverlapSq at ⊢
  apply csSup_le
  · exact ⟨_,fun _ _ => 1,wordProductOverlapSq_factor_one w h1,rfl⟩
  · rintro _ ⟨p,hp,rfl⟩
    rw [finiteWeightedInner_scale_left, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left (wordProductOverlapSq_test_le w f hw p hp) (sq_nonneg _)

theorem wordProductOverlapSq_scale {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (c : ℝ) (hc : c ≠ 0)
    (hw : ∀ i x, 0 ≤ w i x) (h1 : ∀ i, ∑ x, w i x = 1) :
    wordProductOverlapSq w (fun x => (c:ℂ)*f x) = c^2*wordProductOverlapSq w f := by
  apply le_antisymm (wordProductOverlapSq_scale_le w f c hw h1)
  have he : (fun x => ((c⁻¹ : ℝ):ℂ)*((c:ℂ)*f x)) = f := by
    funext x
    rw [← mul_assoc, ← Complex.ofReal_mul,inv_mul_cancel₀ hc,Complex.ofReal_one,one_mul]
  have H := wordProductOverlapSq_scale_le w (fun x => (c:ℂ)*f x) c⁻¹ hw h1
  rw [he] at H
  have HH := mul_le_mul_of_nonneg_left H (sq_nonneg c)
  rwa [← mul_assoc, inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hc),one_mul] at HH

theorem bernoulliMaskOverlapSq_scale {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (c k : ℝ) (hc : c ≠ 0)
    (hw : ∀ i x, 0 ≤ w i x) (h1 : ∀ i, ∑ x, w i x = 1) :
    bernoulliMaskOverlapSq k w (fun x => (c:ℂ)*f x) = c^2*bernoulliMaskOverlapSq k w f := by
  simp only [bernoulliMaskOverlapSq_eq_restrictionSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have h (x : {i : I // a.1 i = true} → S) :
      maskSlice (fun i => a.1 i = true) (fun y => (c:ℂ)*f y) a.2 x =
        (c:ℂ)*maskSlice (fun i => a.1 i = true) f a.2 x := rfl
  rw [funext h, wordProductOverlapSq_scale (fun i : {i : I // a.1 i = true} => w i.val)
    (maskSlice (fun i => a.1 i = true) f a.2) c hc (fun i => hw i.val) (fun i => h1 i.val)]
  ring

theorem nearMaximalSwap_inverse_any {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i x, 0 < w i x)
    (hn : wordL2Energy w f ≤ 1) (hnear : (19:ℝ)/20 ≤ wordSwapEnergy w f f) :
    hasWordProductOverlap w f (1-2*(1-wordSwapEnergy w f f)) := by
  let e := Fintype.equivFin I
  let W (j : Fin (Fintype.card I)) := w (e.symm j)
  let F (x : Fin (Fintype.card I) → S) := f ((wordReindex e).symm x)
  have hu := wordL2Energy_reindex e w f
  have he := wordSwapEnergy_reindex e w f f
  have H := nearMaximalSwap_inverse (Fintype.card I) W F (fun i => hw (e.symm i))
    (hu.trans_le hn) (hnear.trans_eq he.symm)
  change hasWordProductOverlap W F _ at H
  rw [he] at H
  have HB := hasWordProductOverlap_reindex e.symm W F _ H
  have hF (x : I → S) : F ((wordReindex e.symm).symm x) = f x := by
    apply congrArg f
    funext i
    simp
  simpa only [W,hF,Equiv.symm_symm,Equiv.symm_apply_apply] using HB

end Green17
#print axioms Green17.bernoulliMaskOverlapSq_scale
#print axioms Green17.nearMaximalSwap_inverse_any
