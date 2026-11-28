module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring

public section
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {J : Type*}

/-- Covariance-Wick polynomial for a list of occurrences. The same
primitive may appear more than once; different list slots are distinct. -/
noncomputable def covarianceWick (K : J → J → ℝ) (x : J → ℝ) : List J → ℝ
  | [] => 1
  | a :: L => x a * covarianceWick K x L -
      ∑ j : Fin L.length, K a (L.get j) * covarianceWick K x (L.eraseIdx j.val)
termination_by L => L.length
decreasing_by
  all_goals simp only [List.length_cons, List.length_eraseIdx]
  all_goals first | omega | (split <;> omega)

@[simp] theorem covarianceWick_nil (K : J → J → ℝ) (x : J → ℝ) :
    covarianceWick K x [] = 1 := by rw [covarianceWick]

theorem covarianceWick_cons (K : J → J → ℝ) (x : J → ℝ) (a : J) (L : List J) :
    covarianceWick K x (a :: L) = x a * covarianceWick K x L -
      ∑ j : Fin L.length, K a (L.get j) * covarianceWick K x (L.eraseIdx j.val) := by
  rw [covarianceWick]

/-- Multiplication by a coordinate inserts a fresh occurrence or pairs it
against one existing occurrence. -/
theorem coordinate_mul_covarianceWick (K : J → J → ℝ) (x : J → ℝ)
    (a : J) (L : List J) :
    x a * covarianceWick K x L = covarianceWick K x (a :: L) +
      ∑ j : Fin L.length, K a (L.get j) * covarianceWick K x (L.eraseIdx j.val) := by
  rw [covarianceWick_cons]
  ring

end Green17.SymmetricChaos
