module
public import Green17.SortedInfluenceBudget
public import Green17.ModeInfluences

public section
open scoped BigOperators
namespace Green17.PhaseHaar

@[expose] noncomputable def influenceWeight (B : ℕ → ℝ) (r : ℕ) : ℝ :=
  (1/2 : ℝ)^(r+1) / (1+B r)

theorem influenceWeight_pos (B : ℕ → ℝ) (hB : ∀ r, 0 ≤ B r) (r : ℕ) :
    0 < influenceWeight B r := by
  have hh : 0 ≤ B r := hB r
  unfold influenceWeight
  positivity

theorem halfWeight_sum (n : ℕ) :
    (∑ r ∈ Finset.range n, (1/2 : ℝ)^(r+1)) = 1-(1/2 : ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ (1/2 : ℝ) n]
    ring

/-- One common dimension-dependent site ordering works for a countable
collection of bounded influence budgets, not merely one prechosen test. -/
theorem exists_countableInfluenceOrder
    (N : ℕ → ℕ) (I : ∀ i, ℕ → Fin (N i) → ℝ) (B : ℕ → ℝ)
    (hB : ∀ r, 0 ≤ B r) (hI : ∀ i r s, 0 ≤ I i r s)
    (hBudget : ∀ i r, (∑ s, I i r s) ≤ B r) :
    ∃ e : ∀ i, Equiv.Perm (Fin (N i)),
      ∀ i r m (s : Fin (N i)), r < i → m ≤ s.val →
        influenceWeight B r * I i r (e i s) ≤ 1/(m+1 : ℝ) := by
  let W i (s : Fin (N i)) := ∑ r ∈ Finset.range i, influenceWeight B r * I i r s
  have hW i s : 0 ≤ W i s := Finset.sum_nonneg fun r _ =>
    mul_nonneg (influenceWeight_pos B hB r).le (hI i r s)
  have hBW i : (∑ s, W i s) ≤ 1 := by
    unfold W
    rw [Finset.sum_comm]
    have H : (∑ r ∈ Finset.range i, ∑ s, influenceWeight B r * I i r s) ≤
        ∑ r ∈ Finset.range i, (1/2 : ℝ)^(r+1) := by
      apply Finset.sum_le_sum
      intro r _
      rw [← Finset.mul_sum]
      apply (mul_le_mul_of_nonneg_left (hBudget i r) (influenceWeight_pos B hB r).le).trans
      unfold influenceWeight
      have hpos : 0 < 1+B r := by linarith [hB r]
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      have hhalf : 0 ≤ (1/2 : ℝ)^(r+1) := by positivity
      nlinarith [hhalf]
    exact H.trans (by
      rw [halfWeight_sum]
      exact sub_le_self _ (by positivity))
  choose e _ he using fun i => exists_sorted_tailBudget (W i) (hW i)
  refine ⟨e,fun i r m s hr hs => ?_⟩
  have H := Finset.single_le_sum
    (f := fun r => influenceWeight B r * I i r (e i s))
    (fun r _ => mul_nonneg (influenceWeight_pos B hB r).le (hI i r (e i s)))
    (Finset.mem_range.2 hr)
  exact H.trans ((he i m s hs).trans (div_le_div_of_nonneg_right (hBW i) (by positivity)))

#print axioms exists_countableInfluenceOrder
end Green17.PhaseHaar
