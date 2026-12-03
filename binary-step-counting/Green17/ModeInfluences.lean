module
public import Green17.HeterogeneousDegreeQuartic

public section
open scoped BigOperators
namespace Green17

variable {K : Type*} [Fintype K] [DecidableEq K] [Zero K] {n : ℕ}

/-- Squared coefficient mass of the modes that involve a given coordinate. -/
@[expose] noncomputable def modeInfluence (c : (Fin n → K) → ℝ) (i : Fin n) : ℝ :=
  ∑ k, if k i = 0 then 0 else (c k)^2

theorem modeInfluence_nonneg (c : (Fin n → K) → ℝ) (i : Fin n) :
    0 ≤ modeInfluence c i := by
  exact Finset.sum_nonneg fun k _ => by split <;> positivity

theorem sum_modeInfluence (c : (Fin n → K) → ℝ) :
    ∑ i, modeInfluence c i = ∑ k, (varyingDegree k : ℝ)*(c k)^2 := by
  unfold modeInfluence
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have h (i : Fin n) : (if k i = 0 then 0 else (c k)^2) =
      (if k i ≠ 0 then (c k)^2 else 0) := by by_cases hi : k i = 0 <;> simp [hi]
  simp_rw [h]
  rw [← Finset.sum_filter]
  simp [varyingDegree, nsmul_eq_mul]

theorem sum_modeInfluence_le (c : (Fin n → K) → ℝ) (d : ℕ)
    (hc : ∀ k, d < varyingDegree k → c k = 0) :
    ∑ i, modeInfluence c i ≤ (d : ℝ)*∑ k, (c k)^2 := by
  rw [sum_modeInfluence, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  by_cases h : varyingDegree k ≤ d
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _)
  · simp [hc k (lt_of_not_ge h)]

/-- Coordinates unaffected by replacement stay in the constant block, while
all dependence on the replaced coordinate sits in the active coefficient mask. -/
@[expose] noncomputable def activeModeCoeffs (c : (Fin n → K) → ℝ) (i : Fin n) :
    (Fin n → K) → ℝ := fun k => if k i = 0 then 0 else c k

@[expose] noncomputable def inactiveModeCoeffs (c : (Fin n → K) → ℝ) (i : Fin n) :
    (Fin n → K) → ℝ := fun k => if k i = 0 then c k else 0

theorem activeModeCoeffs_energy (c : (Fin n → K) → ℝ) (i : Fin n) :
    ∑ k, (activeModeCoeffs c i k)^2 = modeInfluence c i := by
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k i = 0 <;> simp [modeInfluence, activeModeCoeffs, h]

theorem activeModeCoeffs_degree (c : (Fin n → K) → ℝ) (i : Fin n) (d : ℕ)
    (hc : ∀ k, d < varyingDegree k → c k = 0) :
    ∀ k, d < varyingDegree k → activeModeCoeffs c i k = 0 := by
  intro k hk
  simp [activeModeCoeffs, hc k hk]

theorem modeCoeff_split (c : (Fin n → K) → ℝ) (i : Fin n) (k : Fin n → K) :
    c k = inactiveModeCoeffs c i k + activeModeCoeffs c i k := by
  by_cases h : k i = 0 <;> simp [inactiveModeCoeffs, activeModeCoeffs, h]

#print axioms sum_modeInfluence_le
end Green17
