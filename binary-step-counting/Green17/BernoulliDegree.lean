module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-! A finite product Bernoulli moment and its quantitative degree-tail estimate. -/

public section

open scoped BigOperators

namespace Green17

/-- One-coordinate Bernoulli weights, used to encode the squared norms of the
centered and constant parts of a unit phase. -/
@[expose] def bernoulliAtom (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- Product Bernoulli weight of a Boolean pattern of active coordinates. -/
@[expose] noncomputable def bernoulliWeight {I : Type*} [Fintype I] (p : I → ℝ)
    (u : I → Bool) : ℝ := ∏ i, bernoulliAtom (p i) (u i)

/-- The number of active coordinates in a Boolean pattern. -/
noncomputable def activeDegree {I : Type*} [Fintype I] (u : I → Bool) : ℕ :=
  ∑ i, if u i then 1 else 0

theorem bernoulliWeight_nonneg {I : Type*} [Fintype I] (p : I → ℝ)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (u : I → Bool) :
    0 ≤ bernoulliWeight p u := by
  unfold bernoulliWeight
  apply Finset.prod_nonneg
  intro i _
  cases h : u i
  · simpa [bernoulliAtom, h] using sub_nonneg.mpr (h1 i)
  · simpa [bernoulliAtom, h] using h0 i

/-- Product Bernoulli weights have total mass one. -/
theorem sum_bernoulliWeight {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) :
    ∑ u : I → Bool, bernoulliWeight p u = 1 := by
  classical
  unfold bernoulliWeight
  rw [← Fintype.prod_sum]
  have h (i : I) : ∑ b : Bool, bernoulliAtom (p i) b = 1 := by
    simp [bernoulliAtom]
  simp only [h, Finset.prod_const_one]

/-- Restrict one coordinate to be active; its total Bernoulli mass is its marginal parameter. -/
theorem bernoulli_weighted_indicator {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (j : I) :
    ∑ u : I → Bool, (if u j then (1 : ℝ) else 0) * bernoulliWeight p u = p j := by
  let g : I → Bool → ℝ := fun i b =>
    (if i = j then (if b then (1 : ℝ) else 0) else 1) * bernoulliAtom (p i) b
  have hu (u : I → Bool) : (if u j then (1 : ℝ) else 0) * bernoulliWeight p u =
      ∏ i, g i (u i) := by
    dsimp [g, bernoulliWeight]
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Fintype.prod_eq_single j]
    · simp
    · intro i hij
      simp [hij]
  simp only [hu, ← Fintype.prod_sum]
  rw [Fintype.prod_eq_single j]
  · simp [g, bernoulliAtom]
  · intro i hij
    simp [g, hij, bernoulliAtom]

/-- The expected number of active coordinates is the sum of the marginal parameters. -/
theorem bernoulli_expected_degree {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) :
    ∑ u : I → Bool, (activeDegree u : ℝ) * bernoulliWeight p u =
      ∑ i, p i := by
  unfold activeDegree
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have h (u : I → Bool) : ((if u i then 1 else 0 : ℕ) : ℝ) =
      (if u i then (1 : ℝ) else 0) := by cases u i <;> simp
  simpa only [h] using bernoulli_weighted_indicator p i

/-- The weight of all support patterns of degree at least a positive integer is
bounded by the expected degree divided by that threshold. -/
theorem bernoulli_degree_tail {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (D : ℕ) (hD : 0 < D) :
    ∑ u : I → Bool, (if D ≤ activeDegree u then bernoulliWeight p u else 0) ≤
      (∑ i, p i) / (D : ℝ) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  apply (le_div_iff₀ hDr).2
  rw [mul_comm _ (D : ℝ), Finset.mul_sum, ← bernoulli_expected_degree p]
  apply Finset.sum_le_sum
  intro u _
  have hnon := bernoulliWeight_nonneg p h0 h1 u
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hnon
  · rw [mul_zero]
    positivity

end Green17
