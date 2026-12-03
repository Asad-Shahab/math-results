module
public import Green17.CovarianceWickPolynomial
public import Mathlib.Algebra.BigOperators.Group.List.Defs

public section
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {J : Type*}

abbrev WickLinearCombination (J : Type*) := List (ℝ × List J)

@[expose] noncomputable def wickLinearEval (K : J → J → ℝ) (x : J → ℝ)
    (terms : WickLinearCombination J) : ℝ :=
  (terms.map (fun t => t.1 * covarianceWick K x t.2)).sum

theorem wickLinearEval_append (K : J → J → ℝ) (x : J → ℝ)
    (L R : WickLinearCombination J) :
    wickLinearEval K x (L++R) = wickLinearEval K x L + wickLinearEval K x R := by
  simp [wickLinearEval]

noncomputable def wickMultiplicationTerms (K : J → J → ℝ) (a : J)
    (t : ℝ × List J) : WickLinearCombination J :=
  (t.1,a::t.2) :: List.ofFn (fun i : Fin t.2.length =>
    (t.1 * K a (t.2.get i), t.2.eraseIdx i.val))

theorem wickMultiplicationTerms_eval (K : J → J → ℝ) (x : J → ℝ)
    (a : J) (t : ℝ × List J) :
    wickLinearEval K x (wickMultiplicationTerms K a t) =
      x a * (t.1 * covarianceWick K x t.2) := by
  rcases t with ⟨c,L⟩
  unfold wickLinearEval wickMultiplicationTerms
  simp only [List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn]
  rw [mul_left_comm (x a), coordinate_mul_covarianceWick, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by
    change (c * K a (L.get i)) * covarianceWick K x (L.eraseIdx i.val) = _
    exact mul_assoc _ _ _)

theorem wickMultiplyLinear_eval (K : J → J → ℝ) (x : J → ℝ)
    (a : J) (L : WickLinearCombination J) :
    wickLinearEval K x (L.flatMap (wickMultiplicationTerms K a)) =
      x a * wickLinearEval K x L := by
  induction L with
  | nil => simp [wickLinearEval]
  | cons t L ih =>
    rw [List.flatMap_cons, wickLinearEval_append, wickMultiplicationTerms_eval, ih]
    change _ = x a * (t.1 * covarianceWick K x t.2 + wickLinearEval K x L)
    rw [mul_add]

/-- Explicit expansion of an ordinary monomial into covariance-Wick words.
No enumeration of matchings or removal of duplicates is needed. -/
noncomputable def monomialWickExpansion (K : J → J → ℝ) : List J → WickLinearCombination J
  | [] => [(1, [])]
  | a::L => (monomialWickExpansion K L).flatMap (wickMultiplicationTerms K a)

theorem monomialWickExpansion_eval (K : J → J → ℝ) (x : J → ℝ) (L : List J) :
    wickLinearEval K x (monomialWickExpansion K L) = (L.map x).prod := by
  induction L with
  | nil => simp [monomialWickExpansion, wickLinearEval]
  | cons a L ih =>
    rw [monomialWickExpansion, wickMultiplyLinear_eval, ih, List.map_cons, List.prod_cons]

#print axioms monomialWickExpansion_eval
end Green17.SymmetricChaos
