module
public import Green17.OverlapNormalization
public import Green17.SwapBoostNumerics

/-! Base case, and uniform statement to be propagated down the swap bands. -/
public section
open scoped BigOperators
namespace Green17

theorem bernoulliMaskOverlapSq_one {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) :
    bernoulliMaskOverlapSq 1 w f = wordProductOverlapSq w f := by
  classical
  let b₀ : I → Bool := fun _ => true
  unfold bernoulliMaskOverlapSq
  rw [Finset.sum_eq_single b₀]
  · have hprod : (∏ i, if b₀ i then (1:ℝ) else 1-1) = 1 := by simp [b₀]
    rw [hprod,one_mul]
    unfold maskExpectedOverlapSq
    let u : Unique ({i : I // ¬b₀ i = true} → S) :=
      ⟨⟨fun i => (i.property rfl).elim⟩,fun z => funext fun i => (i.property rfl).elim⟩
    letI := u
    rw [Fintype.sum_unique]
    have hw : (∏ i : {i : I // ¬b₀ i = true}, w i.val ((default : _ → S) i)) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      exact False.elim (i.property rfl)
    rw [hw,one_mul]
    let e : I ≃ {i : I // b₀ i = true} :=
      ⟨fun i => ⟨i,rfl⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
    exact wordProductOverlapSq_reindex e w f
  · intro b _ hb
    have h : ∃ i, b i = false := by
      by_contra! h'
      apply hb
      funext i
      cases hi : b i
      · exact (h' i hi).elim
      · rfl
    obtain ⟨i,hi⟩ := h
    have hprod : (∏ j, if b j then (1:ℝ) else 1-1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hprod,zero_mul]
  · simp

theorem wordProductOverlapSq_of_overlap {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (d : ℝ) (hd : 0 ≤ d)
    (hw : ∀ i x, 0 ≤ w i x) (h : hasWordProductOverlap w f d) :
    d^2 ≤ wordProductOverlapSq w f := by
  obtain ⟨p,hp,hp'⟩ := h
  exact (pow_le_pow_left₀ hd hp' 2).trans (wordProductOverlapSq_test_le w f hw p hp)

/-- Uniform parameters over all finite coordinate and alphabet spaces.
The bound B is for a unit-energetic function. -/
@[expose] def SwapBandInverse (q₀ : ℝ) : Prop :=
  ∀ B : ℝ, 0 < B →
    ∃ p L : ℝ, 0 < p ∧ p ≤ 1 ∧ 0 < L ∧
    ∀ (I S : Type) [Fintype I] [DecidableEq I] [Fintype S]
      (w : I → S → ℝ) (f : (I → S) → ℂ),
      (∀ i x, 0 < w i x) → (∀ i, ∑ x, w i x = 1) →
      (∀ x, ‖f x‖ ≤ B) → wordL2Energy w f = 1 →
      q₀ ≤ HalfSwapState.normalizedSwap w f →
      L ≤ bernoulliMaskOverlapSq p w f

theorem SwapBandInverse_near_base {q₀ : ℝ} (hq₀ : (98:ℝ)/100 ≤ q₀) :
    SwapBandInverse q₀ := by
  intro B _
  refine ⟨1, (9/10)^2, by norm_num,le_rfl,by norm_num,?_⟩
  intro I S _ _ _ w f hw _ _ he hq
  have hsq : (19:ℝ)/20 ≤ wordSwapEnergy w f f := by
    unfold HalfSwapState.normalizedSwap at hq
    rw [he,div_one] at hq
    have h := hq₀.trans hq
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 98/100) h 2
    rw [Real.sq_sqrt (wordSwapEnergy_nonneg w f f (fun i x => (hw i x).le))] at h2
    norm_num at h2
    exact (by norm_num : (19:ℝ)/20 ≤ 2401/2500).trans h2
  have hA := nearMaximalSwap_inverse_any w f hw he.le hsq
  have hB := hasWordProductOverlap_mono w f (show (9:ℝ)/10 ≤
    1-2*(1-wordSwapEnergy w f f) from by linarith) hA
  rw [bernoulliMaskOverlapSq_one]
  exact wordProductOverlapSq_of_overlap w f _ (by norm_num) (fun i x => (hw i x).le) hB

end Green17
#print axioms Green17.SwapBandInverse_near_base
