module

public import Green17.PhaseSplit
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-! The scalar bounded-energy subgroup from Section 3 of the written argument. -/

public section

open Filter
open scoped BigOperators

namespace Green17

abbrev ScalarPhaseArray (N : ℕ → ℕ) := (n : ℕ) → Fin (N n) → AddCircle (1 : ℝ)

@[expose] noncomputable def scalarPhaseEnergy {N : ℕ → ℕ} (v : ScalarPhaseArray N) (n : ℕ) : ℝ :=
  ∑ i, ‖v n i‖ ^ 2

/-- Bounded energy along a filter, specialized to a free ultrafilter in the paper. -/
@[expose] noncomputable def boundedPhaseSubgroup (N : ℕ → ℕ) (U : Filter ℕ) :
    AddSubgroup (ScalarPhaseArray N) where
  carrier := {v | ∃ M : ℝ, ∀ᶠ n in U, scalarPhaseEnergy v n ≤ M}
  zero_mem' := ⟨0, Filter.Eventually.of_forall (by intro n; simp [scalarPhaseEnergy])⟩
  neg_mem' := by
    rintro v ⟨M, hM⟩
    exact ⟨M, hM.mono (by intro n hn; simpa [scalarPhaseEnergy] using hn)⟩
  add_mem' := by
    rintro v w ⟨M, hM⟩ ⟨K, hK⟩
    refine ⟨2 * (M + K), (hM.and hK).mono ?_⟩
    rintro n ⟨hv, hw⟩
    calc
      scalarPhaseEnergy (v + w) n ≤ ∑ i, (2 * (‖v n i‖ ^ 2 + ‖w n i‖ ^ 2)) := by
        unfold scalarPhaseEnergy
        apply Finset.sum_le_sum
        intro i _
        change ‖v n i + w n i‖ ^ 2 ≤ _
        have h := norm_add_le (v n i) (w n i)
        have hs := mul_self_le_mul_self (norm_nonneg _) h
        nlinarith [sq_nonneg (‖v n i‖ - ‖w n i‖)]
      _ = 2 * (scalarPhaseEnergy v n + scalarPhaseEnergy w n) := by
        unfold scalarPhaseEnergy
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ _ := by linarith

/-- Division of a closest real lift gives a circle root of no larger norm. -/
theorem exists_circle_root_norm_le (x : AddCircle (1 : ℝ)) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : AddCircle (1 : ℝ), m • y = x ∧ ‖y‖ ≤ ‖x‖ := by
  obtain ⟨a⟩ := x
  change ∃ y : AddCircle (1 : ℝ), m • y = (a : AddCircle (1 : ℝ)) ∧
    ‖y‖ ≤ ‖(a : AddCircle (1 : ℝ))‖
  let b : ℝ := a - (round a : ℝ)
  have hmc : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  refine ⟨(↑(b / (m : ℝ)) : AddCircle (1 : ℝ)), ?_, ?_⟩
  · rw [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ hmc]
    simp [b]
  · calc
      ‖(↑(b / (m : ℝ)) : AddCircle (1 : ℝ))‖ ≤ ‖b / (m : ℝ)‖ :=
        QuotientAddGroup.norm_mk_le_norm
      _ ≤ |b| := by
        rw [Real.norm_eq_abs, abs_div]
        have h : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
        exact div_le_self (abs_nonneg _) h
      _ = ‖(a : AddCircle (1 : ℝ))‖ := by
        simp only [b, AddCircle.norm_eq, inv_one, one_mul, mul_one]

/-- Bounded-energy phase arrays can be divided by any nonzero integer in the subgroup. -/
@[instance_reducible] noncomputable def boundedPhase_divisible (N : ℕ → ℕ) (U : Filter ℕ) :
    DivisibleBy (boundedPhaseSubgroup N U) ℤ := by
  classical
  have hr : ∀ x : boundedPhaseSubgroup N U, ∀ m : ℤ, m ≠ 0 →
      ∃ y : boundedPhaseSubgroup N U, m • y = x := by
    intro x m hm
    let y : ScalarPhaseArray N := fun n i => Classical.choose
      (exists_circle_root_norm_le (x.val n i) m hm)
    have hy : ∀ n i, m • y n i = x.val n i ∧ ‖y n i‖ ≤ ‖x.val n i‖ :=
      fun n i => Classical.choose_spec (exists_circle_root_norm_le (x.val n i) m hm)
    obtain ⟨M, hM⟩ := x.property
    have hmem : y ∈ boundedPhaseSubgroup N U := by
      refine ⟨M, hM.mono ?_⟩
      intro n hn
      apply le_trans _ hn
      unfold scalarPhaseEnergy
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (norm_nonneg _) (hy n i).2 2
    refine ⟨⟨y, hmem⟩, ?_⟩
    apply Subtype.ext
    funext n i
    exact (hy n i).1
  exact
    { div := fun x m => if hm : m = 0 then 0 else Classical.choose (hr x m hm)
      div_zero := by intro x; simp
      div_cancel := by
        intro m x hm
        simp only [dite_eq_right hm]
        exact Classical.choose_spec (hr x m hm) }

/-- The actual scalar array splitting from Section 3 gives a retraction onto bounded energy. -/
theorem exists_boundedPhase_retraction (N : ℕ → ℕ) (U : Filter ℕ) :
    ∃ r : ScalarPhaseArray N →+ boundedPhaseSubgroup N U,
      r.comp (boundedPhaseSubgroup N U).subtype =
        AddMonoidHom.id (boundedPhaseSubgroup N U) := by
  let _ := boundedPhase_divisible N U
  exact exists_phase_retraction _

end Green17
