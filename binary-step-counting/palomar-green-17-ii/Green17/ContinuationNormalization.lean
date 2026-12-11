module
public import Green17.BlockProbeOverlapLeft
public import Green17.FixedTimeAggregation
public import Green17.ActualTerminalDichotomy

/-! Undo unit-energy normalization after applying the inductive
continuation, and recover the precise raw/side conditional statistic. -/
public section
open scoped BigOperators
namespace Green17

theorem positive_sqrt_inv_sq {E : ℝ} (he : 0 < E) : (√E)⁻¹^2 = E⁻¹ := by
  rw [inv_pow,Real.sq_sqrt he.le]

theorem sqrt_inv_sq_lower_unscale {E L R : ℝ} (he : 0 < E)
    (h : L ≤ (√E)⁻¹^2 * R) : L*E ≤ R := by
  rw [positive_sqrt_inv_sq he, ← div_eq_inv_mul] at h
  exact (le_div_iff₀ he).mp h

theorem normalizedSwap_normalize {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i x, 0 ≤ w i x)
    (he : 0 < wordL2Energy w f) :
    HalfSwapState.normalizedSwap w (fun x => ((√(wordL2Energy w f))⁻¹:ℝ) * (f x : ℂ)) =
      HalfSwapState.normalizedSwap w f := by
  let F (x : I → S) := (((√(wordL2Energy w f))⁻¹:ℝ):ℂ) * f x
  have h := normalizedSwap_scale_unit w f hw he
  change HalfSwapState.normalizedSwap w F = _
  unfold HalfSwapState.normalizedSwap at ⊢
  rw [h.1, div_one, h.2]
  exact Real.sqrt_sq (normalizedSwap_nonneg w f hw)

theorem bernoulli_blockMean_scale {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) (c p : ℝ) (hc : c ≠ 0)
    (hw : ∀ i x, 0 ≤ w i x) (h1 : ∀ i, ∑ x, w i x = 1) :
    (∑ a : {i : I // i ∉ m} → S, outsideWeight m w a *
      bernoulliMaskOverlapSq p (fun i : ↥m => w i.val) (sliceMask m a (fun y => (c:ℂ)*f y))) =
    c^2 * ∑ a : {i : I // i ∉ m} → S, outsideWeight m w a *
      bernoulliMaskOverlapSq p (fun i : ↥m => w i.val) (sliceMask m a f) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hh : sliceMask m a (fun y => (c:ℂ)*f y) = fun x => (c:ℂ)*sliceMask m a f x := rfl
  rw [hh,bernoulliMaskOverlapSq_scale (fun i : ↥m => w i.val) (sliceMask m a f) c p hc (fun i => hw i.val) (fun i => h1 i.val)]
  ring

theorem rawContinuationScore_at_memory {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (p : ℝ) (t : ℕ)
    (h1 : ∀ i, ∑ x, w i x = 1) (h : ColoredHistory I S t)
    (o : I → Option S) (ho : o = halfActionOutput h.2) :
    rawContinuationScore w f p h =
      bernoulliMaskOverlapSq p (fun i : HalfActive o => w i.val) (halfActiveSlice o f) := by
  subst o
  exact optionMerge_expectedOverlapSq p w f _ h1

theorem sideContinuationScore_at_memory {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (p : ℝ) (side : Bool) (t : ℕ)
    (h1 : ∀ i, ∑ x, w i x = 1) (h : ColoredHistory I S t)
    (o : I → Option S) (ho : o = halfActionOutput h.2) (m : Finset (HalfActive o))
    (hcolor : ∀ i : HalfActive o, i ∈ m ↔ h.1 i.val = side) :
    let v (i : HalfActive o) := w i.val
    let g := halfActiveSlice o f
    sideContinuationScore w f p side h =
      ∑ a : {i : HalfActive o // i ∉ m} → S, outsideWeight m v a *
        bernoulliMaskOverlapSq p (fun i : ↥m => v i.val) (sliceMask m a g) := by
  subst o
  exact coloredTail_expectedOverlapSq _ m h.1 side hcolor w f p h1

end Green17
#print axioms Green17.normalizedSwap_normalize
#print axioms Green17.bernoulli_blockMean_scale
#print axioms Green17.sideContinuationScore_at_memory
