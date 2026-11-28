module
public import Green17.AdaptiveSuccess

/-! A successful bounded adaptive process has a positive mass at a fixed
stopping time. This does not condition the unconditional restriction law. -/
public section
open scoped BigOperators
namespace Green17
open Classical

@[expose] noncomputable def firstStopMass {State Z : Type*} [Fintype Z]
    (p : State → Z → ℝ) (step : State → Z → State)
    (stop : State → Prop) (good : State → Z → Prop) : ℕ → State → ℝ
  | 0, s => if stop s then 1 else 0
  | n+1, s => if stop s then 0 else
      ∑ z, if good s z then p s z * firstStopMass p step stop good n (step s z) else 0

theorem firstStopMass_nonneg {State Z : Type*} [Fintype Z]
    (p : State → Z → ℝ) (step : State → Z → State) (stop : State → Prop)
    (good : State → Z → Prop) (hp : ∀ s z, 0 ≤ p s z)
    (n : ℕ) (s : State) : 0 ≤ firstStopMass p step stop good n s := by
  induction n generalizing s with
  | zero => rw [firstStopMass]; split <;> norm_num
  | succ n ih =>
    rw [firstStopMass]
    split
    · rfl
    · apply Finset.sum_nonneg
      intro z _
      split
      · exact mul_nonneg (hp s z) (ih _)
      · rfl

/-- Every chain of n successful nonterminal transitions from s must end at
a terminal state. An early stop satisfies this predicate vacuously. -/
@[expose] def stopsBy {State Z : Type*} (step : State → Z → State)
    (stop : State → Prop) (good : State → Z → Prop) : ℕ → State → Prop
  | 0, s => stop s
  | n+1, s => ¬stop s → ∀ z, good s z → stopsBy step stop good n (step s z)

theorem adaptiveSuccessMass_eq_sum_firstStopMass {State Z : Type*} [Fintype Z]
    (p : State → Z → ℝ) (step : State → Z → State) (stop : State → Prop)
    (good : State → Z → Prop) (n : ℕ) (s : State)
    (h : stopsBy step stop good n s) :
    adaptiveSuccessMass p step stop good n s =
      ∑ t ∈ Finset.range (n+1), firstStopMass p step stop good t s := by
  induction n generalizing s with
  | zero => simpa [adaptiveSuccessMass, firstStopMass] using (show stop s from h)
  | succ n ih =>
    rw [adaptiveSuccessMass, Finset.sum_range_succ']
    by_cases hs : stop s
    · simp [hs, firstStopMass]
    · rw [ite_eq_right hs]
      simp only [firstStopMass, hs, ite_false, add_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : good s z
      · simp only [hz, ite_true, ← Finset.mul_sum]
        rw [ih _ (h hs z hz)]
      · simp [hz]

theorem exists_firstStopMass_ge {State Z : Type*} [Fintype Z]
    (p : State → Z → ℝ) (step : State → Z → State) (stop : State → Prop)
    (good : State → Z → Prop) (n : ℕ) (s : State)
    (h : stopsBy step stop good n s) (b : ℝ)
    (hb : b ≤ adaptiveSuccessMass p step stop good n s) :
    ∃ t ≤ n, b / (n+1 : ℝ) ≤ firstStopMass p step stop good t s := by
  rw [adaptiveSuccessMass_eq_sum_firstStopMass p step stop good n s h] at hb
  by_contra! hc
  have hlt : (∑ t ∈ Finset.range (n+1), firstStopMass p step stop good t s) <
      ∑ _t ∈ Finset.range (n+1), b / (n+1 : ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_add_one)
    intro t ht
    exact hc t (Nat.le_of_lt_succ (Finset.mem_range.mp ht))
  have hn : (n+1 : ℝ) ≠ 0 := by positivity
  simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, hn,
    mul_comm (n+1 : ℝ)] at hlt
  exact (not_lt_of_ge hb) hlt


/-- An invariant upper cap and guaranteed per-step potential increments give
a uniform horizon. The strict inequality excludes a nonterminal final state. -/
theorem stopsBy_of_potential_cap {State Z : Type*}
    (step : State → Z → State) (stop : State → Prop) (good : State → Z → Prop)
    (Inv : State → Prop) (V : State → ℝ) (C d : ℝ)
    (hcap : ∀ s, Inv s → ¬stop s → V s ≤ C)
    (hg : ∀ s z, Inv s → ¬stop s → good s z →
      Inv (step s z) ∧ V s + d ≤ V (step s z))
    (n : ℕ) (s : State) (hs : Inv s) (hV : C < V s + n*d) :
    stopsBy step stop good n s := by
  induction n generalizing s with
  | zero =>
    change stop s
    by_contra hn
    have h := hcap s hs hn
    simpa using (not_lt_of_ge h) (by simpa using hV)
  | succ n ih =>
    intro hstop z hz
    obtain ⟨hInv,hgain⟩ := hg s z hs hstop hz
    apply ih _ hInv
    push_cast at hV
    linarith

/-- Combined lower bound for the mass of a successful adaptive process
stopping at one deterministic time no later than the potential horizon. -/
theorem exists_firstStopMass_ge_pow_of_potential_cap {State Z : Type*} [Fintype Z]
    (p : State → Z → ℝ) (step : State → Z → State) (stop : State → Prop)
    (good : State → Z → Prop) (Inv : State → Prop) (V : State → ℝ) (C d b : ℝ)
    (hcap : ∀ s, Inv s → ¬stop s → V s ≤ C)
    (hg : ∀ s z, Inv s → ¬stop s → good s z →
      Inv (step s z) ∧ V s + d ≤ V (step s z))
    (hb : 0 ≤ b) (hb₁ : b ≤ 1) (hp : ∀ s z, 0 ≤ p s z)
    (hstep : ∀ s, Inv s → ¬ stop s → b ≤ ∑ z, if good s z then p s z else 0)
    (n : ℕ) (s : State) (hs : Inv s) (hV : C < V s + n*d) :
    ∃ t ≤ n, b^n / (n+1 : ℝ) ≤ firstStopMass p step stop good t s := by
  apply exists_firstStopMass_ge p step stop good n s
    (stopsBy_of_potential_cap step stop good Inv V C d hcap hg n s hs hV)
  exact adaptiveSuccessMass_ge_pow p step stop good Inv b hb hb₁ hp hstep
    (fun x z hx hstop hz => (hg x z hx hstop hz).1) n s hs

end Green17
#print axioms Green17.firstStopMass_nonneg
#print axioms Green17.adaptiveSuccessMass_eq_sum_firstStopMass
#print axioms Green17.exists_firstStopMass_ge
#print axioms Green17.stopsBy_of_potential_cap
#print axioms Green17.exists_firstStopMass_ge_pow_of_potential_cap
