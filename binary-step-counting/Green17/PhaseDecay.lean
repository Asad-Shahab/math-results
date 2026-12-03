module

public import Green17.PhaseEnergy
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Basic

/-! Scalar energy versus escape to infinity, and the tensorized phase decay estimate. -/

public section

open Filter
open scoped BigOperators Topology

namespace Green17

/-- An array outside the bounded-energy subgroup has energy tending to infinity
along the ultrafilter. -/
theorem energy_tendsto_atTop_of_not_bounded {N : ℕ → ℕ} (U : Ultrafilter ℕ)
    (v : ScalarPhaseArray N) (h : v ∉ boundedPhaseSubgroup N U) :
    Tendsto (scalarPhaseEnergy v) (U : Filter ℕ) atTop := by
  refine tendsto_atTop.2 fun C => ?_
  have hnot : ¬ (∀ᶠ n in (U : Filter ℕ), scalarPhaseEnergy v n ≤ C) :=
    fun hC => h ⟨C, hC⟩
  exact (Ultrafilter.eventually_not.2 hnot).mono fun _ hx => (lt_of_not_ge hx).le

/-- The moduli of the product of local character means decay exponentially
in the sum of their norm deficits. -/
theorem norm_prod_le_exp_neg_deficit {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    ‖∏ i ∈ s, z i‖ ≤ Real.exp (-(∑ i ∈ s, (1 - ‖z i‖))) := by
  rw [Complex.norm_prod, ← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro i _
    exact norm_nonneg (z i)
  · intro i _
    simpa only [neg_sub, sub_add_cancel] using Real.add_one_le_exp (‖z i‖ - 1)

/-- A diverging sum of norm deficits forces the product of local character means
to tend to zero along the given filter. -/
theorem product_tendsto_zero_of_deficit_tendsto_atTop (U : Filter ℕ) (N : ℕ → ℕ)
    (z : (n : ℕ) → Fin (N n) → ℂ)
    (h : Tendsto (fun n => ∑ i, (1 - ‖z n i‖)) U atTop) :
    Tendsto (fun n => ∏ i, z n i) U (𝓝 0) := by
  apply squeeze_zero_norm
  · intro n
    exact norm_prod_le_exp_neg_deficit Finset.univ (z n)
  · exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)

end Green17
