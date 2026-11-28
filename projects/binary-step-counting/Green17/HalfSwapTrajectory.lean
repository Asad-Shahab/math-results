module
public import Green17.HalfSwapState

/-! Exact trajectory bounds: every successful transition spends one unit
of the rank budget, increases potential, and retains geometric energy. -/
public section
open scoped BigOperators
namespace Green17
namespace HalfSwapState

theorem walk_bounds {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (C γ : ℝ)
    (hC : 0 < C) (hw : ∀ i x, 0 < w i x) (stop : HalfSwapState I S → Prop)
    (t : ℕ) (s : HalfSwapState I S) (a : Fin t → HalfAction I S)
    (ha : isFirstStopOnWord (next w f C γ hw) stop (IsGood w f C γ) t s a) :
    let s' := actionWalk (next w f C γ hw) t s a
    let κ := (γ^2/8)/(C+γ^2/4+1)
    s'.rankBudget = s.rankBudget+t ∧
    swapResidualPotential (s.weights w) (s.target f) s.approx C + t*(γ^2/4) ≤
      swapResidualPotential (s'.weights w) (s'.target f) s'.approx C ∧
    κ^t * wordL2Energy (s.weights w) (s.target f) ≤ wordL2Energy (s'.weights w) (s'.target f) := by
  dsimp only
  let κ := (γ^2/8)/(C+γ^2/4+1)
  have hk : 0 ≤ κ := by
    have hd : 0 < C+γ^2/4+1 := by nlinarith [sq_nonneg γ]
    exact div_nonneg (div_nonneg (sq_nonneg γ) (by norm_num)) hd.le
  induction t generalizing s with
  | zero => simp [actionWalk]; exact ⟨le_rfl, le_rfl⟩
  | succ t ih =>
    obtain ⟨_,hgood,ht⟩ := ha
    let s₁ := next w f C γ hw s (a 0)
    have hR : s₁.rankBudget = s.rankBudget+1 := next_rankBudget w f C γ hw s (a 0) hgood
    obtain ⟨_,hE,hV,_⟩ := next_inequalities w f C γ hw s (a 0) hgood
    obtain ⟨hr,hv,he⟩ := ih s₁ (fun j => a j.succ) ht
    rw [actionWalk]
    refine ⟨?_,?_,?_⟩
    · rw [hr,hR]; omega
    · push_cast
      exact le_trans (by linarith) hv
    · have hE' : κ * wordL2Energy (s.weights w) (s.target f) ≤
          wordL2Energy (s₁.weights w) (s₁.target f) := by
        simpa only [κ, div_mul_eq_mul_div] using hE
      change κ^(t+1) * _ ≤ _
      rw [pow_succ, mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left hE' (pow_nonneg hk _)) he

end HalfSwapState
end Green17
#print axioms Green17.HalfSwapState.walk_bounds
