module
public import Green17.WickMonomialExpansion
public import Mathlib.Algebra.MvPolynomial.Eval

public section
open MvPolynomial
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {J : Type*}

noncomputable def covarianceWickPoly (K : J → J → ℝ) : List J → MvPolynomial J ℝ
  | [] => 1
  | a::L => X a * covarianceWickPoly K L -
      ∑ j : Fin L.length, C (K a (L.get j)) * covarianceWickPoly K (L.eraseIdx j.val)
termination_by L => L.length
decreasing_by
  all_goals simp only [List.length_cons, List.length_eraseIdx]
  all_goals first | omega | (split <;> omega)

theorem eval_covarianceWickPoly (K : J → J → ℝ) (x : J → ℝ) (L : List J) :
    eval x (covarianceWickPoly K L) = covarianceWick K x L := by
  match L with
  | [] => simp [covarianceWickPoly]
  | a::L =>
    rw [covarianceWickPoly, covarianceWick_cons]
    simp only [map_sub,map_mul,eval_X,map_sum,eval_C]
    congr 1
    · rw [eval_covarianceWickPoly]
    · exact Finset.sum_congr rfl (fun j _ => by rw [eval_covarianceWickPoly])
termination_by L.length
decreasing_by
  all_goals simp only [List.length_cons, List.length_eraseIdx]
  all_goals first | omega | (split <;> omega)

noncomputable def wickLinearPoly (K : J → J → ℝ) : WickLinearCombination J → MvPolynomial J ℝ
  | [] => 0
  | (c,L)::T => C c * covarianceWickPoly K L + wickLinearPoly K T

theorem eval_wickLinearPoly (K : J → J → ℝ) (x : J → ℝ) (T : WickLinearCombination J) :
    eval x (wickLinearPoly K T) = wickLinearEval K x T := by
  induction T with
  | nil => simp [wickLinearPoly,wickLinearEval]
  | cons t T ih =>
    rcases t with ⟨c,L⟩
    change eval x (C c * covarianceWickPoly K L + wickLinearPoly K T) =
      c * covarianceWick K x L + wickLinearEval K x T
    rw [map_add,map_mul,eval_C,eval_covarianceWickPoly,ih]

theorem monomial_exists_word (u : J →₀ ℕ) (c : ℝ) :
    ∃ L : List J, ∀ x : J → ℝ, eval x (monomial u c) = c * (L.map x).prod := by
  have h (v : J →₀ ℕ) (a : ℝ) := induction_on_monomial
    (motive := fun p => ∃ b : ℝ, ∃ L : List J, ∀ x : J → ℝ, eval x p = b * (L.map x).prod)
    (fun b => ⟨b,[],fun x => by simp⟩)
    (fun p j ⟨b,L,hL⟩ => ⟨b,j::L,fun x => by
      rw [map_mul,eval_X,hL,List.map_cons,List.prod_cons]; ring⟩) v a
  obtain ⟨b,L,hL⟩ := h u c
  have hb : c=b := by simpa [eval_monomial,Finsupp.prod] using hL (fun _ => 1)
  exact ⟨L,fun x => hb ▸ hL x⟩

#print axioms eval_wickLinearPoly
end Green17.SymmetricChaos
