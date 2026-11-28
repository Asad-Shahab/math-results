module
public import Green17.HalfSwapStopping

/-! The actual successful terminal states satisfy the normalized score
dichotomy in the swap inverse iteration. -/
public section
open scoped BigOperators
namespace Green17
namespace HalfSwapState

@[expose] noncomputable def normalizedSwap {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (w : I → S → ℝ) (f : (I → S) → ℂ) : ℝ :=
  √(wordSwapEnergy w f f) / wordL2Energy w f

theorem walk_certified_of_pos {I S : Type}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ : ℝ) (hw : ∀ i x, 0 < w i x)
    (stop : HalfSwapState I S → Prop) (t : ℕ) (ht : 0 < t)
    (s : HalfSwapState I S) (a : Fin t → HalfAction I S)
    (ha : isFirstStopOnWord (next w f C γ hw) stop (IsGood w f C γ) t s a) :
    let e := actionWalk (next w f C γ hw) t s a
    IsTopMaskSchmidt e.split (e.weights w) (e.target f) e.approx e.rankBudget := by
  induction t generalizing s with
  | zero => omega
  | succ n ih =>
    obtain ⟨_,hg,hrest⟩ := ha
    rw [actionWalk]
    cases n with
    | zero =>
      rw [actionWalk]
      exact next_certified w f C γ hw s (a 0) hg
    | succ n =>
      exact ih (Nat.succ_pos _) _ _ hrest

theorem initial_potential {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C : ℝ) (color : I → Bool)
    (hE : 0 < wordL2Energy w f) :
    swapResidualPotential ((initial color).weights w) ((initial color).target f)
      (initial color).approx C = C*normalizedSwap w f-1 := by
  unfold swapResidualPotential normalizedSwap
  simp only [show (initial (S := S) color).approx = (fun _ => 0) by rfl, sub_zero]
  rw [initial_energy,initial_swap]
  field_simp

theorem successful_terminal_scores {I S : Type}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ : ℝ) (N t : ℕ)
    (hw : ∀ i x, 0 < w i x) (hC : 0 < C) (hγ : 0 < γ)
    (hE : 0 < wordL2Energy w f) (hNt : t ≤ N) (hN : 2 ≤ (N:ℝ)*(γ^2/4))
    (hγscore : γ ≤ normalizedSwap w f)
    (color : I → Bool) (a : Fin t → HalfAction I S)
    (ha : isFirstStopOnWord (next w f C γ hw) (Stop w f γ N) (IsGood w f C γ) t
      (initial color) a) :
    let e := actionWalk (next w f C γ hw) t (initial color) a
    let κ := (γ^2/8)/(C+γ^2/4+1)
    let v := e.weights w
    let g := e.target f
    e.rankBudget = t ∧ 0 < t ∧
    IsTopMaskSchmidt e.split v g e.approx t ∧
    κ^N * wordL2Energy w f ≤ wordL2Energy v g ∧
    0 < wordL2Energy v g ∧
    normalizedSwap w f - 1/C ≤ normalizedSwap v g ∧
    ((t = N ∧ normalizedSwap w f + 1/C ≤ normalizedSwap v g) ∨
      (t < N ∧ √(wordSwapEnergy v (fun x => g x-e.approx x) (fun x => g x-e.approx x)) <
        γ*wordL2Energy v g)) := by
  dsimp only
  let e := actionWalk (next w f C γ hw) t (initial color) a
  let κ := (γ^2/8)/(C+γ^2/4+1)
  let v := e.weights w
  let g := e.target f
  let E := wordL2Energy v g
  let D := wordL2Energy v (fun x => g x-e.approx x)
  obtain ⟨hr,hv,hen⟩ := walk_bounds w f C γ hC hw (Stop w f γ N) t (initial color) a ha
  have hr' : e.rankBudget = t := by simpa [initial,e] using hr
  rw [initial_potential w f C color hE] at hv
  rw [initial_energy] at hen
  have hden : 0 < C+γ^2/4+1 := by linarith [sq_nonneg γ]
  have hκ : 0 < κ := div_pos (by positivity) hden
  have hκ₁ : κ ≤ 1 := (div_le_one hden).2 (by linarith [sq_nonneg γ])
  have hFloor : κ^N*wordL2Energy w f ≤ E :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hκ.le hκ₁ hNt) hE.le).trans hen
  have hEp : 0 < E := (mul_pos (pow_pos hκ _) hE).trans_le hFloor
  have hD : 0 ≤ D := wordL2Energy_nonneg v _ (fun i x => (hw i.val x).le)
  have hv' : C*normalizedSwap w f-1+(t:ℝ)*(γ^2/4) ≤
      C*normalizedSwap v g-D/E := by
    have heq : swapResidualPotential v g e.approx C = C*normalizedSwap v g-D/E := by
      unfold swapResidualPotential normalizedSwap
      change (C*√(wordSwapEnergy v g g)-D)/E = C*(√(wordSwapEnergy v g g)/E)-D/E
      rw [sub_div, mul_div_assoc]
    exact hv.trans_eq heq
  have hscore := swap_terminal_score t hC (div_nonneg hD hEp.le) hv'
  have hInv := actionWalk_terminal_of_firstStop (next w f C γ hw) (Stop w f γ N)
    (IsGood w f C γ) (GoodInvariant w f C γ (wordL2Energy w f) N)
    (next_goodInvariant w f C γ _ N hw hC) t (initial color)
    (initial_goodInvariant w f C γ N color) a ha
  have hNo : ∀ (tt : ℕ), tt = 0 → ∀ aa : Fin tt → HalfAction I S,
      ¬isFirstStopOnWord (next w f C γ hw) (Stop w f γ N) (IsGood w f C γ) tt (initial color) aa := by
    intro tt h0t aa hf
    subst tt
    have H : Stop w f γ N (initial color) := hf
    rcases H with h | h
    · have h0 : N = 0 := by simpa [initial] using h
      norm_num [h0] at hN
    · unfold residualSwap at h
      simp only [show (initial (S := S) color).approx = (fun _ => 0) by rfl,sub_zero] at h
      rw [initial_energy,initial_swap] at h
      exact (not_lt_of_ge ((le_div_iff₀ hE).mp hγscore)) h
  have ht : 0 < t := Nat.pos_of_ne_zero (fun h => hNo t h a ha)
  have hcert := walk_certified_of_pos w f C γ hw (Stop w f γ N) t ht (initial color) a ha
  change IsTopMaskSchmidt e.split v g e.approx e.rankBudget at hcert
  rw [hr'] at hcert
  refine ⟨hr',ht,hcert,hFloor,hEp,hscore.1,?_⟩
  by_cases he : t=N
  · exact Or.inl ⟨he,hscore.2 (by simpa [he] using hN)⟩
  · have hlt := lt_of_le_of_ne hNt he
    rcases hInv.2 with h | h
    · exact False.elim (Nat.not_le_of_lt hlt (h.trans hr'.le))
    · exact Or.inr ⟨hlt,h⟩

end HalfSwapState
end Green17
#print axioms Green17.HalfSwapState.successful_terminal_scores
