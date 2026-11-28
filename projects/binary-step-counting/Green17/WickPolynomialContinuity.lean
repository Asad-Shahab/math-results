module
public import Green17.WickMonomialExpansion
public import Mathlib.Topology.Algebra.Ring.Real

public section
namespace Green17.SymmetricChaos

variable {J E : Type*} [TopologicalSpace E]

theorem continuous_covarianceWick_comp (K : J → J → ℝ) (z : E → J → ℝ)
    (hz : ∀ j, Continuous fun x => z x j) (L : List J) :
    Continuous fun x => covarianceWick K (z x) L := by
  match L with
  | [] => simpa only [covarianceWick_nil] using (continuous_const : Continuous (fun _ : E => (1:ℝ)))
  | a::L =>
    simp only [covarianceWick_cons]
    exact ((hz a).mul (continuous_covarianceWick_comp K z hz L)).sub
      (continuous_finsetSum _ fun j _ => continuous_const.mul
        (continuous_covarianceWick_comp K z hz (L.eraseIdx j.val)))
termination_by L.length
decreasing_by
  all_goals simp only [List.length_cons, List.length_eraseIdx]
  all_goals first | omega | (split <;> omega)

theorem continuous_wickLinearEval_comp (K : J → J → ℝ) (z : E → J → ℝ)
    (hz : ∀ j, Continuous fun x => z x j) (L : WickLinearCombination J) :
    Continuous fun x => wickLinearEval K (z x) L := by
  induction L with
  | nil => simpa [wickLinearEval] using (continuous_const : Continuous (fun _ : E => (0:ℝ)))
  | cons t L ih =>
    change Continuous (fun x => t.1 * covarianceWick K (z x) t.2 + wickLinearEval K (z x) L)
    exact (continuous_const.mul (continuous_covarianceWick_comp K z hz t.2)).add ih

#print axioms continuous_wickLinearEval_comp
end Green17.SymmetricChaos
