module
public import Green17.ContinuationNormalization
public import Green17.SwapInductionParameters

/-! One complete inductive step for the qualitative swap inverse. -/
public section
open scoped BigOperators
namespace Green17
open HalfSwapState
open Classical

set_option maxHeartbeats 2200000 in
theorem swapBandInverse_step (a s ρ C γ : ℝ) (N : ℕ)
    (ha : 0 < a) (has : a ≤ s) (hs : s < 98/100)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hρ₂ : ρ^2 = a/2)
    (hC : 0 < C) (hγ : 0 < γ) (hγa : γ ≤ a)
    (hcut : √γ ≤ ((ρ/1000)^2/48)*ρ) (hN : 2 ≤ (N:ℝ)*(γ^2/4))
    (heB : 1/C ≤ a*((ρ/1000)^2/6)/16) (heS : 1/C ≤ 1/1000)
    (IH : SwapBandInverse (s+1/C)) : SwapBandInverse s := by
  unfold SwapBandInverse at IH ⊢
  intro B hB
  let κ := (γ^2/8)/(C+γ^2/4+1)
  let U := κ^N
  let M := B/√U
  let l := √((ρ/1000)^2*ρ^4/10)
  let M' := 2*M+(M/l+N*M/ρ)
  let d₀ := min (1/2) (min l (ρ/√(N:ℝ)))
  have hNpos : 0 < (N:ℝ) := by
    by_contra! h
    have h0 : (N:ℝ) = 0 := le_antisymm h (by positivity)
    norm_num [h0] at hN
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hU : 0 < U := pow_pos hκ _
  have hM : 0 < M := div_pos hB (Real.sqrt_pos.mpr hU)
  have hl : 0 < l := by dsimp [l]; positivity
  have hM' : 0 < M' := by dsimp only [M']; positivity
  have hd₀ : 0 < d₀ := lt_min (by norm_num) (lt_min hl (by positivity))
  obtain ⟨p,L,hp,hp₁,hL,hIH⟩ := IH M' hM'
  let b := min 1 ((γ^2/2)*((γ^2/8)*U/((C+γ^2/4+1)*B^2)))
  let mass := b^N/(N+1 : ℝ)
  let k := L * U * min 1 (d₀^2)
  have hb : 0 < b := lt_min zero_lt_one (by positivity)
  have hm : 0 < mass := by dsimp only [mass]; positivity
  have hk : 0 < k := mul_pos (mul_pos hL hU) (lt_min zero_lt_one (sq_pos_of_pos hd₀))
  refine ⟨(1/2)^(N+1)*p, mass*k/3, by positivity, ?_, by positivity, ?_⟩
  · calc
      _ ≤ (1/2:ℝ)^(N+1)*1 := mul_le_mul_of_nonneg_left hp₁ (by positivity)
      _ ≤ 1 := by rw [mul_one]; exact pow_le_one₀ (by norm_num) (by norm_num)
  intro I S _ _ _ w f hw hw1 hf hE hscore
  letI : DecidableEq S := Classical.decEq S
  have hw0 (i : I) (x : S) := (hw i x).le
  have hEp : 0 < wordL2Energy w f := by rw [hE]; norm_num
  obtain ⟨t,ht,hmass⟩ := exists_averaged_good_stop w f C γ B N hw hw1 hC hγ hB hf hEp
  let A (h : ColoredHistory I S t) :=
    isFirstStopOnWord (next w f C γ hw) (Stop w f γ N) (IsGood w f C γ) t (initial h.1) h.2
  have hmA : mass ≤ finiteEventMass (coloredHistoryMass w) A := by
    rw [← firstStopMass_average_eq_coloredHistoryEvent]
    simpa only [hE,mul_one,U,κ,b,mass] using hmass
  let Raw (h : ColoredHistory I S t) := k ≤ rawContinuationScore w f p h
  let Left (h : ColoredHistory I S t) := k ≤ sideContinuationScore w f p false h
  let Right (h : ColoredHistory I S t) := k ≤ sideContinuationScore w f p true h
  apply fixedTime_threeContinuation_bound w f p k mass t N hp.le hp₁ hk.le ht hw0 hw1
    A Raw Left Right hmA _ (fun _ h => h) (fun _ h => h) (fun _ h => h)
  intro h hgood
  let z := actionWalk (next w f C γ hw) t (initial h.1) h.2
  let v := z.weights w
  let g := z.target f
  let E := wordL2Energy v g
  let c := (√E)⁻¹
  let F (x : HalfActive z.memory → S) := (c:ℂ)*g x
  have hmemo : z.memory = halfActionOutput h.2 := by
    have H := actionWalk_tracking_of_firstStop (next w f C γ hw) (Stop w f γ N)
      (IsGood w f C γ) (fun z : HalfSwapState I S => z.memory)
      (fun z a _ ha => next_memory w f C γ hw z a ha) t (initial h.1) h.2 hgood
    change z.memory = halfRun t (fun _ => none) h.2 at H
    exact H.trans (halfRun_initial _ _)
  have hcolor : z.TracksColors h.1 :=
    (actionWalk_terminal_of_firstStop (next w f C γ hw) (Stop w f γ N) (IsGood w f C γ)
      (TracksColors h.1) (fun z a hz _ ha => next_tracksColors w f C γ hw z a ha h.1 hz)
      t (initial h.1) (initial_tracksColors (S := S) h.1) h.2 hgood).1
  have hcolor' (i : HalfActive z.memory) : i ∈ z.splitᶜ ↔ h.1 i.val = false := by
    rw [Finset.mem_compl]
    exact (not_congr (hcolor i)).trans (by cases h.1 i.val <;> simp)
  obtain ⟨hUe,hEe,_,hFE,hFB,hbranch⟩ :=
    successful_terminal_improvement w f C γ ρ a s B N t hw hw1 hC hγ hγa hρ hρ₁ hρ₂ hcut
      ha has hs hscore heB heS hE hB.le hf ht hN h.1 h.2 hgood
  have hc : c ≠ 0 := (inv_pos.mpr (Real.sqrt_pos.mpr hEe)).ne'
  have hv i x : 0 ≤ v i x := hw0 i.val x
  have hv' i x : 0 < v i x := hw i.val x
  have hv1 i : ∑ x, v i x = 1 := hw1 i.val
  have hbraw : k ≤ L*E := by
    have H : L*U*min 1 (d₀^2) ≤ L*U :=
      mul_le_of_le_one_right (mul_nonneg hL.le hU.le) (min_le_left _ _)
    exact H.trans (mul_le_mul_of_nonneg_left hUe hL.le)
  have hbs (d : ℝ) (hd : d₀ ≤ d) : k ≤ (L*‖(d:ℂ)‖^2)*E := by
    have hd' : d₀^2 ≤ ‖(d:ℂ)‖^2 := by
      rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
      exact pow_le_pow_left₀ hd₀.le hd 2
    calc
      _ ≤ (L*U)*‖(d:ℂ)‖^2 := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hd') (mul_nonneg hL.le hU.le)
      _ = (L*‖(d:ℂ)‖^2)*U := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hUe (by positivity)
  have applyIH {J : Type} [Fintype J] [DecidableEq J]
      (w' : J → S → ℝ) (f' : (J → S) → ℂ)
      (hwp : ∀ i x, 0 < w' i x) (hw1' : ∀ i, ∑ x, w' i x = 1)
      (hB' : ∀ x, ‖f' x‖ ≤ M') (hE' : wordL2Energy w' f' = 1)
      (hq : (s+1/C)^2 ≤ wordSwapEnergy w' f' f') :
      L ≤ bernoulliMaskOverlapSq p w' f' := by
    apply hIH J S w' f' hwp hw1' hB' hE'
    unfold normalizedSwap
    rw [hE',div_one]
    exact (Real.le_sqrt (add_nonneg (ha.trans_le has).le (by positivity) : 0 ≤ s+1/C) (wordSwapEnergy_nonneg w' f' f' (fun i x => (hwp i x).le))).2 hq
  rcases hbranch with hRaw | hLeft | hRight
  · left
    have hq : s+1/C ≤ normalizedSwap v F := by
      exact hRaw.trans_eq (normalizedSwap_normalize v g hv hEe).symm
    have H := hIH (HalfActive z.memory) S v F hv' hv1 hFB hFE hq
    change L ≤ bernoulliMaskOverlapSq p v (fun x => (c:ℂ)*g x) at H
    rw [bernoulliMaskOverlapSq_scale v g c p hc hv hv1] at H
    have HR := sqrt_inv_sq_lower_unscale hEe H
    change k ≤ rawContinuationScore w f p h
    rw [rawContinuationScore_at_memory w f p t hw1 h z.memory hmemo]
    exact hbraw.trans HR
  · right; left
    obtain ⟨probe,H,d,hprobe,hunit,hq,hB',hd,_,hcol⟩ := hLeft
    have HI := applyIH (fun i : {i : HalfActive z.memory // i ∉ z.split} => v i.val) H
      (fun i => hv' i.val) (fun i => hv1 i.val) hB' hunit hq
    have HB := blockProbe_bernoulli_overlap_left z.split v F H probe (d:ℂ) p hp.le hp₁ hv hv1 hprobe hcol
    have HX := (mul_le_mul_of_nonneg_right HI (sq_nonneg ‖(d:ℂ)‖)).trans HB
    rw [bernoulli_blockMean_scale z.splitᶜ v g c p hc hv hv1] at HX
    change k ≤ sideContinuationScore w f p false h
    rw [sideContinuationScore_at_memory w f p false t hw1 h z.memory hmemo z.splitᶜ hcolor']
    exact (hbs d hd).trans (sqrt_inv_sq_lower_unscale hEe HX)
  · right; right
    obtain ⟨probe,H,d,hprobe,hunit,hq,hB',hd,_,hcol⟩ := hRight
    have HI := applyIH (fun i : ↥z.split => v i.val) H
      (fun i => hv' i.val) (fun i => hv1 i.val) hB' hunit hq
    have HB := blockProbe_bernoulli_overlap_right z.split v F H probe (d:ℂ) p hp.le hp₁ hv hv1 hprobe hcol
    have HX := (mul_le_mul_of_nonneg_right HI (sq_nonneg ‖(d:ℂ)‖)).trans HB
    rw [bernoulli_blockMean_scale z.split v g c p hc hv hv1] at HX
    change k ≤ sideContinuationScore w f p true h
    rw [sideContinuationScore_at_memory w f p true t hw1 h z.memory hmemo z.split hcolor]
    exact (hbs d hd).trans (sqrt_inv_sq_lower_unscale hEe HX)

/-- BKLM VI Theorem 5 in its qualitative squared-overlap form, with a
uniform positive retain density and lower bound on expected overlap. -/
theorem qualitativeSwapInverse (a : ℝ) (ha : 0 < a) : SwapBandInverse a := by
  by_cases h : 98/100 ≤ a
  · exact SwapBandInverse_near_base h
  · obtain ⟨ρ,C,γ,N,hρ,hρ₁,hρ₂,hC,hγ,hγa,hcut,hN,he,heB,heS⟩ :=
      exists_swap_induction_parameters a ha (by linarith)
    apply positive_score_band_descent SwapBandInverse a (98/100) (1/C) he
      (fun _ hs => SwapBandInverse_near_base hs)
    intro s has hs hIH
    exact swapBandInverse_step a s ρ C γ N ha has hs hρ hρ₁ hρ₂ hC hγ hγa hcut hN heB heS hIH

end Green17
#print axioms Green17.swapBandInverse_step
#print axioms Green17.qualitativeSwapInverse
