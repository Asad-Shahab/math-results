module
public import Green17.HalfSwapColors
public import Green17.AveragedFirstStop

/-! A uniform lower bound for the actual adaptive scheme, averaged over
the initial fair partition, at one deterministic time. -/
public section
open scoped BigOperators
namespace Green17
namespace HalfSwapState
open Classical

@[expose] noncomputable def residualSwap {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (s : HalfSwapState I S) : ℝ :=
  √(wordSwapEnergy (s.weights w) (fun x => s.target f x-s.approx x)
    (fun x => s.target f x-s.approx x))

@[expose] def Stop {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (γ : ℝ) (N : ℕ)
    (s : HalfSwapState I S) : Prop :=
  N ≤ s.rankBudget ∨ s.residualSwap w f < γ*wordL2Energy (s.weights w) (s.target f)

@[expose] def GoodInvariant {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ E₀ : ℝ) (N : ℕ)
    (s : HalfSwapState I S) : Prop :=
  s.rankBudget ≤ N ∧
  ((γ^2/8)/(C+γ^2/4+1))^s.rankBudget * E₀ ≤ wordL2Energy (s.weights w) (s.target f) ∧
  MaskRankLE s.rankBudget s.split s.approx ∧
  wordL2Energy (s.weights w) (fun x => s.target f x-s.approx x) ≤
    wordL2Energy (s.weights w) (s.target f)

theorem initial_goodInvariant {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ : ℝ) (N : ℕ) (color : I → Bool) :
    (initial color).GoodInvariant w f C γ (wordL2Energy w f) N := by
  refine ⟨Nat.zero_le _,?_,maskRankLE_zero _ _,?_⟩
  · simpa [initial] using (initial_energy w f color).ge
  · change wordL2Energy _ (fun x => (initial color).target f x-0) ≤ _
    simp only [sub_zero,le_refl]

theorem next_goodInvariant {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ E₀ : ℝ) (N : ℕ)
    (hw : ∀ i x, 0 < w i x) (hC : 0 < C)
    (s : HalfSwapState I S) (a : HalfAction I S) (hs : s.GoodInvariant w f C γ E₀ N)
    (hst : ¬s.Stop w f γ N) (ha : s.IsGood w f C γ a) :
    (next w f C γ hw s a).GoodInvariant w f C γ E₀ N := by
  let κ := (γ^2/8)/(C+γ^2/4+1)
  have hκ : 0 ≤ κ := div_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
    (by linarith [sq_nonneg γ])
  have hr := next_rankBudget w f C γ hw s a ha
  have hNotRank : s.rankBudget < N := lt_of_not_ge fun h => hst (Or.inl h)
  obtain ⟨hm,hE,_,hD⟩ := next_inequalities w f C γ hw s a ha
  refine ⟨by simpa [hr] using Nat.succ_le_of_lt hNotRank,?_,by simpa [hr] using hm,hD⟩
  have he := mul_le_mul_of_nonneg_left hs.2.1 hκ
  have hE' : κ * wordL2Energy (s.weights w) (s.target f) ≤
      wordL2Energy ((next w f C γ hw s a).weights w) ((next w f C γ hw s a).target f) := by
    simpa only [κ,div_mul_eq_mul_div] using hE
  change κ^((next w f C γ hw s a).rankBudget) * E₀ ≤ _
  rw [hr,pow_succ',mul_assoc]
  exact he.trans hE'

theorem stopsBy_rank {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ : ℝ) (N : ℕ)
    (hw : ∀ i x, 0 < w i x) (t : ℕ) (s : HalfSwapState I S)
    (h : N ≤ s.rankBudget+t) :
    stopsBy (next w f C γ hw) (Stop w f γ N) (IsGood w f C γ) t s := by
  induction t generalizing s with
  | zero =>
    change s.Stop w f γ N
    exact Or.inl (by simpa using h)
  | succ t ih =>
    intro _ a ha
    apply ih
    rw [next_rankBudget w f C γ hw s a ha]
    omega

/-- A lower bound for probability of reaching a successful terminal state
at a common deterministic time, after averaging all initial colors. -/
theorem exists_averaged_good_stop {I S : Type} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ B : ℝ) (N : ℕ)
    (hw : ∀ i x, 0 < w i x) (h1 : ∀ i, ∑ x, w i x = 1)
    (hC : 0 < C) (hγ : 0 < γ) (hB : 0 < B) (hf : ∀ x, ‖f x‖ ≤ B)
    (hE₀ : 0 < wordL2Energy w f) :
    let κ := (γ^2/8)/(C+γ^2/4+1)
    let b := min 1 ((γ^2/2)*((γ^2/8)*(κ^N*wordL2Energy w f)/((C+γ^2/4+1)*B^2)))
    ∃ t ≤ N, b^N/(N+1 : ℝ) ≤ ∑ color : I → Bool, ((1/2 : ℝ)^Fintype.card I) *
      firstStopMass (fun _ => halfActionMass w) (next w f C γ hw)
        (Stop w f γ N) (IsGood w f C γ) t (initial color) := by
  classical
  let κ := (γ^2/8)/(C+γ^2/4+1)
  let L := κ^N*wordL2Energy w f
  let b := min 1 ((γ^2/2)*((γ^2/8)*L/((C+γ^2/4+1)*B^2)))
  let Inv := GoodInvariant w f C γ (wordL2Energy w f) N
  have hden : 0 < C+γ^2/4+1 := by linarith [sq_nonneg γ]
  have hκ : 0 < κ := div_pos (by positivity) hden
  have hκ₁ : κ ≤ 1 := (div_le_one hden).2 (by linarith [sq_nonneg γ])
  have hL : 0 < L := mul_pos (pow_pos hκ _) hE₀
  have hb : 0 ≤ b := by
    exact le_min zero_le_one (by positivity)
  have hb₁ : b ≤ 1 := min_le_left _ _
  have hstep (s : HalfSwapState I S) (hi : Inv s) (hs : ¬s.Stop w f γ N) :
      b ≤ ∑ a, if s.IsGood w f C γ a then halfActionMass w a else 0 := by
    have hle : L ≤ wordL2Energy (s.weights w) (s.target f) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hκ.le hκ₁ hi.1) hE₀.le).trans hi.2.1
    have hbig : γ*wordL2Energy (s.weights w) (s.target f) ≤ s.residualSwap w f :=
      le_of_not_gt (fun h => hs (Or.inr h))
    refine (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
        (mul_nonneg hden.le (sq_nonneg B))) (by positivity)).trans ?_)
    exact good_mass w f C γ B s hw h1 hC hγ hB hf (hL.trans_le hle) hi.2.2.1 hi.2.2.2 hbig
  have hμ : ∑ _c : I → Bool, (1/2 : ℝ)^Fintype.card I = 1 := by
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,
      Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
    norm_num
  apply exists_averaged_firstStopMass_ge (fun _ => halfActionMass w) (next w f C γ hw)
    (Stop w f γ N) (IsGood w f C γ) initial (fun _ : I → Bool => (1/2)^Fintype.card I)
    (fun _ => by positivity) hμ N
    (fun color => stopsBy_rank w f C γ N hw N (initial color) (by simp [initial])) (b^N)
  intro color
  exact adaptiveSuccessMass_ge_pow (fun _ => halfActionMass w) (next w f C γ hw)
    (Stop w f γ N) (IsGood w f C γ) Inv b hb hb₁ (fun _ => halfActionMass_nonneg w
      (fun i x => (hw i x).le)) hstep (next_goodInvariant w f C γ _ N hw hC) N
    (initial color) (initial_goodInvariant w f C γ N color)

end HalfSwapState
end Green17
#print axioms Green17.HalfSwapState.exists_averaged_good_stop
