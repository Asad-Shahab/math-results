module
public import Green17.ContinuationCases
public import Green17.UncoloredTailWord
public import Green17.BlockTailLaw
public import Green17.HalfSwapStopping

/-! Aggregate the three conditional continuation branches at a common
deterministic retain density. -/
public section
open scoped BigOperators
namespace Green17

abbrev ColoredHistory (I S : Type*) [Fintype I] [DecidableEq I] (t : ℕ) :=
  (I → Bool) × (Fin t → HalfAction I S)

@[expose] noncomputable def coloredHistoryMass {I S : Type*} [Fintype I] [DecidableEq I]
    (w : I → S → ℝ) {t : ℕ} (h : ColoredHistory I S t) : ℝ :=
  (1/2 : ℝ)^Fintype.card I * ∏ j, halfActionMass w (h.2 j)

@[expose] noncomputable def rawContinuationScore {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (w : I → S → ℝ) (f : (I → S) → ℂ) (p : ℝ)
    {t : ℕ} (h : ColoredHistory I S t) : ℝ :=
  ∑ b : I → Option S, (∏ i, halfOutputMass (w i) p (b i)) *
    optionWordOverlapSq w f (fun i => (halfActionOutput h.2 i).or (b i))

@[expose] noncomputable def sideContinuationScore {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (w : I → S → ℝ) (f : (I → S) → ℂ) (p : ℝ) (side : Bool)
    {t : ℕ} (h : ColoredHistory I S t) : ℝ :=
  ∑ b : I → Bool × S, (∏ i, biasedSymbolMass (w i) p (b i)) *
    optionWordOverlapSq w f (fun i => coloredTailApply side (halfActionOutput h.2 i) (h.1 i,b i))

theorem coloredHistoryMass_nonneg {I S : Type*} [Fintype I] [DecidableEq I]
    (w : I → S → ℝ) (hw : ∀ i x, 0 ≤ w i x) {t : ℕ} (h : ColoredHistory I S t) :
    0 ≤ coloredHistoryMass w h :=
  mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => halfActionMass_nonneg w hw (h.2 j))

theorem rawContinuationScore_nonneg {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (w : I → S → ℝ) (f : (I → S) → ℂ) (p : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hw : ∀ i x, 0 ≤ w i x)
    (hw1 : ∀ i, ∑ x, w i x = 1) {t : ℕ} (h : ColoredHistory I S t) :
    0 ≤ rawContinuationScore w f p h := by
  unfold rawContinuationScore
  apply Finset.sum_nonneg
  intro b _
  refine mul_nonneg (Finset.prod_nonneg fun i _ => ?_) ?_
  · cases b i with
    | none => exact hp
    | some x => exact mul_nonneg (sub_nonneg.mpr hp1) (hw i x)
  · exact wordProductOverlapSq_nonneg _ _ (fun i => hw i.val) (fun i => hw1 i.val)

theorem sideContinuationScore_nonneg {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (w : I → S → ℝ) (f : (I → S) → ℂ) (p : ℝ) (side : Bool)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hw : ∀ i x, 0 ≤ w i x)
    (hw1 : ∀ i, ∑ x, w i x = 1) {t : ℕ} (h : ColoredHistory I S t) :
    0 ≤ sideContinuationScore w f p side h := by
  unfold sideContinuationScore
  apply Finset.sum_nonneg
  intro b _
  refine mul_nonneg (Finset.prod_nonneg fun i _ => ?_) ?_
  · apply mul_nonneg _ (hw i (b i).2)
    split
    · exact hp
    · exact sub_nonneg.mpr hp1
  · exact wordProductOverlapSq_nonneg _ _ (fun i => hw i.val) (fun i => hw1 i.val)

private theorem sum_color_mass (I : Type*) [Fintype I] [DecidableEq I] :
    ∑ _ : I → Bool, (1/2 : ℝ)^Fintype.card I = 1 := by
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
  norm_num

theorem rawContinuationScore_average {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] (w : I → S → ℝ) (f : (I → S) → ℂ)
    (p : ℝ) (t : ℕ) (hw1 : ∀ i, ∑ x, w i x = 1) :
    (∑ h : ColoredHistory I S t, coloredHistoryMass w h * rawContinuationScore w f p h) =
      bernoulliMaskOverlapSq ((1/2)^t*p) w f := by
  rw [Fintype.sum_prod_type]
  let U (a : Fin t → HalfAction I S) :=
    (∏ j, halfActionMass w (a j)) * rawContinuationScore w f p ((fun _ => false),a)
  have hsum : (∑ c : I → Bool, ∑ a : Fin t → HalfAction I S,
      coloredHistoryMass w (c,a) * rawContinuationScore w f p (c,a)) = ∑ a, U a := by
    calc
      _ = ∑ _ : I → Bool, (1/2 : ℝ)^Fintype.card I * ∑ a, U a := by
        apply Finset.sum_congr rfl
        intro c _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        simp only [U,coloredHistoryMass,rawContinuationScore,mul_assoc]
      _ = _ := by rw [← Finset.sum_mul,sum_color_mass,one_mul]
  rw [hsum]
  let F (r : BernoulliRestriction I S) := wordProductOverlapSq
    (fun i : {i : I // r.1 i = true} => w i.val) (maskSlice (fun i => r.1 i = true) f r.2)
  have H := uncoloredTail_after_history_expectation w hw1 t p F
  have he (o : I → Option S) : F (optionAsRestriction o) = optionWordOverlapSq w f o := rfl
  simp_rw [he] at H
  rw [bernoulliMaskOverlapSq_eq_restrictionSum]
  exact H

theorem sideContinuationScore_average {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] (w : I → S → ℝ) (f : (I → S) → ℂ)
    (p : ℝ) (t : ℕ) (side : Bool) (hw1 : ∀ i, ∑ x, w i x = 1) :
    (∑ h : ColoredHistory I S t, coloredHistoryMass w h * sideContinuationScore w f p side h) =
      bernoulliMaskOverlapSq ((1/2)^t*(p/2)) w f := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  let F (r : BernoulliRestriction I S) := wordProductOverlapSq
    (fun i : {i : I // r.1 i = true} => w i.val) (maskSlice (fun i => r.1 i = true) f r.2)
  have H := coloredTail_after_history_expectation w hw1 t p side F
  have he (o : I → Option S) : F (optionAsRestriction o) = optionWordOverlapSq w f o := rfl
  simp_rw [he] at H
  rw [bernoulliMaskOverlapSq_eq_restrictionSum,← H]
  apply Finset.sum_congr rfl
  intro a _
  simp only [coloredHistoryMass,sideContinuationScore]
  rw [show (∑ c : I → Bool, ((1/2 : ℝ)^Fintype.card I * ∏ j, halfActionMass w (a j)) *
        ∑ b : I → Bool × S, (∏ i, biasedSymbolMass (w i) p (b i)) *
          optionWordOverlapSq w f (fun i => coloredTailApply side (halfActionOutput a i) (c i,b i))) =
      (∏ j, halfActionMass w (a j)) *
        ∑ c : I → Bool, ∑ b : I → Bool × S, ((1/2:ℝ)^Fintype.card I * ∏ i, biasedSymbolMass (w i) p (b i)) *
          optionWordOverlapSq w f (fun i => coloredTailApply side (halfActionOutput a i) (c i,b i)) by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro b _
        ring]
  congr 1
  rw [← Fintype.sum_prod_type (fun xy : (I → Bool) × (I → Bool × S) =>
    ((1/2:ℝ)^Fintype.card I * ∏ i, biasedSymbolMass (w i) p (xy.2 i)) *
      optionWordOverlapSq w f (fun i => coloredTailApply side (halfActionOutput a i) (xy.1 i,xy.2 i)))]
  apply Fintype.sum_equiv (pairWordEquiv I Bool (Bool × S))
  intro xy
  change (((1/2 : ℝ)^Fintype.card I) * ∏ i, biasedSymbolMass (w i) p (xy.2 i)) * _ =
    (∏ i, coloredTailMass (w i) p (xy.1 i,xy.2 i)) * _
  congr 1
  simp only [coloredTailMass,biasedSymbolMass,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]

/-- Average lower bounds from any of the three branches at a common time,
and compare their retain densities to a common horizon. -/
theorem fixedTime_threeContinuation_bound {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (p k m : ℝ) (t N : ℕ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hk : 0 ≤ k) (htN : t ≤ N)
    (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (Success Raw Left Right : ColoredHistory I S t → Prop)
    (hm : m ≤ finiteEventMass (coloredHistoryMass w) Success)
    (hcover : ∀ h, Success h → Raw h ∨ Left h ∨ Right h)
    (hR : ∀ h, Raw h → k ≤ rawContinuationScore w f p h)
    (hL : ∀ h, Left h → k ≤ sideContinuationScore w f p false h)
    (hT : ∀ h, Right h → k ≤ sideContinuationScore w f p true h) :
    m*k/3 ≤ bernoulliMaskOverlapSq ((1/2)^(N+1)*p) w f := by
  let μ := coloredHistoryMass (t := t) w
  let d : ℝ := (1/2)^(N+1)*p
  let dt : ℝ := (1/2)^t*(p/2)
  let dr : ℝ := (1/2)^t*p
  have hμ (h : ColoredHistory I S t) : 0 ≤ μ h := coloredHistoryMass_nonneg w hw h
  have hdn : 0 ≤ d := by dsimp [d]; positivity
  have hdt : d ≤ dt := by
    have hpw : (1/2:ℝ)^N ≤ (1/2)^t :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) htN
    dsimp [d,dt]
    rw [pow_succ]
    have he : ((1/2:ℝ)^N * (1/2))*p = (1/2)^N*(p/2) := by ring
    rw [he]
    exact mul_le_mul_of_nonneg_right hpw (by positivity)
  have htr : dt ≤ dr :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hdr1 : dr ≤ 1 := by
    dsimp [dr]
    exact (mul_le_mul_of_nonneg_left hp1 (by positivity)).trans
      (by simpa using pow_le_one₀ (a := (1/2:ℝ)) (by norm_num) (by norm_num) (n := t))
  have hside (side : Bool) (A : ColoredHistory I S t → Prop)
      (hA : m/3 ≤ finiteEventMass μ A)
      (hs : ∀ h, A h → k ≤ sideContinuationScore w f p side h) :
      m*k/3 ≤ bernoulliMaskOverlapSq d w f := by
    have hb := finiteEventMass_mul_le_expectation μ A (sideContinuationScore w f p side) k
      hμ (sideContinuationScore_nonneg w f p side hp hp1 hw hw1) hs
    rw [sideContinuationScore_average w f p t side hw1] at hb
    rw [show m*k/3 = (m/3)*k by ring]
    exact ((mul_le_mul_of_nonneg_right hA hk).trans hb).trans
      (bernoulliMaskOverlapSq_anti d dt hdn hdt (htr.trans hdr1) w f hw hw1)
  rcases finiteEventMass_three_pigeonhole μ Success Raw Left Right hμ hcover m hm with h | h | h
  · have hb := finiteEventMass_mul_le_expectation μ Raw (rawContinuationScore w f p) k hμ
      (rawContinuationScore_nonneg w f p hp hp1 hw hw1) hR
    rw [rawContinuationScore_average w f p t hw1] at hb
    rw [show m*k/3 = (m/3)*k by ring]
    exact ((mul_le_mul_of_nonneg_right h hk).trans hb).trans
      (bernoulliMaskOverlapSq_anti d dr hdn (hdt.trans htr) hdr1 w f hw hw1)
  · exact hside false Left h hL
  · exact hside true Right h hT

/-- Exact conversion from the averaged recursive first-stop mass to the
finite event on colored action histories. -/
theorem firstStopMass_average_eq_coloredHistoryEvent {I S State : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (step : State → HalfAction I S → State)
    (stop : State → Prop) (good : State → HalfAction I S → Prop)
    (init : (I → Bool) → State) (t : ℕ) :
    (∑ c : I → Bool, (1/2 : ℝ)^Fintype.card I *
      firstStopMass (fun _ => halfActionMass w) step stop good t (init c)) =
      finiteEventMass (coloredHistoryMass w)
        (fun h : ColoredHistory I S t => isFirstStopOnWord step stop good t (init h.1) h.2) := by
  classical
  rw [finiteEventMass,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  rw [firstStopMass_eq_actionWordSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : isFirstStopOnWord step stop good t (init c) a <;>
    simp [ha,coloredHistoryMass]

end Green17
