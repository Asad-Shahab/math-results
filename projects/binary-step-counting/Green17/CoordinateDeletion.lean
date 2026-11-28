module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith
public import Green17.PhaseDecay
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Deterministic coordinate deletion for the nonresonant phase argument. -/

public section

open Filter
open scoped BigOperators Topology

namespace Green17

/-- If nonnegative coordinate masses are at most one and reach a target,
some subset reaches the target with overshoot at most one. -/
theorem exists_subset_weight_between {I : Type*} [DecidableEq I]
    (s : Finset I) (h : I → ℝ) (t : ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ h i) (h1 : ∀ i ∈ s, h i ≤ 1)
    (ht : 0 ≤ t) (hreach : t ≤ ∑ i ∈ s, h i) :
    ∃ u ⊆ s, t ≤ ∑ i ∈ u, h i ∧ (∑ i ∈ u, h i) ≤ t + 1 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, Finset.Subset.refl _, ?_, ?_⟩
    · exact hreach
    · simpa using (show 0 ≤ t + 1 by linarith)
  | @insert a s ha ih =>
    by_cases hp : t ≤ ∑ i ∈ s, h i
    · obtain ⟨u, hu, hul, huh⟩ := ih
        (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi)) hp
      exact ⟨u, hu.trans (Finset.subset_insert _ _), hul, huh⟩
    · refine ⟨insert a s, Finset.Subset.refl _, hreach, ?_⟩
      rw [Finset.sum_insert ha]
      linarith [h1 a (Finset.mem_insert_self _ _)]

/-- Select a subset with large deficit and small influence by discarding
coordinates of high influence-to-deficit ratio before choosing the prefix. -/
theorem exists_subset_large_deficit_small_influence {I : Type*} [DecidableEq I]
    (s : Finset I) (h inf : I → ℝ) (t κ B : ℝ)
    (hh0 : ∀ i ∈ s, 0 ≤ h i) (hh1 : ∀ i ∈ s, h i ≤ 1)
    (hi0 : ∀ i ∈ s, 0 ≤ inf i)
    (ht : 0 ≤ t) (hκ : 0 < κ)
    (hbudget : (∑ i ∈ s, inf i) ≤ B)
    (hlarge : κ * t + B ≤ κ * (∑ i ∈ s, h i)) :
    ∃ u ⊆ s, t ≤ ∑ i ∈ u, h i ∧ (∑ i ∈ u, h i) ≤ t + 1 ∧
      (∑ i ∈ u, inf i) ≤ κ * (t + 1) := by
  classical
  let good := s.filter (fun i => inf i ≤ κ * h i)
  let bad := s.filter (fun i => ¬inf i ≤ κ * h i)
  have hg : good ⊆ s := Finset.filter_subset _ _
  have hb : bad ⊆ s := Finset.filter_subset _ _
  have hbad : κ * (∑ i ∈ bad, h i) ≤ B := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ bad, inf i := Finset.sum_le_sum fun i hi =>
        (lt_of_not_ge (Finset.mem_filter.mp hi).2).le
      _ ≤ ∑ i ∈ s, inf i := Finset.sum_le_sum_of_subset_of_nonneg hb
        (fun i hi _ => hi0 i hi)
      _ ≤ B := hbudget
  have hsplit : ∑ i ∈ good, h i + ∑ i ∈ bad, h i = ∑ i ∈ s, h i :=
    Finset.sum_filter_add_sum_filter_not s (fun i => inf i ≤ κ * h i) h
  have hgreach : t ≤ ∑ i ∈ good, h i := by
    apply (mul_le_mul_iff_right₀ hκ).mp
    have hsplit' := congrArg (fun x : ℝ => κ * x) hsplit
    rw [mul_add] at hsplit'
    linarith
  obtain ⟨u, hu, hreach, hupper⟩ := exists_subset_weight_between good h t
    (fun i hi => hh0 i (hg hi)) (fun i hi => hh1 i (hg hi)) ht hgreach
  refine ⟨u, hu.trans hg, hreach, hupper, ?_⟩
  calc
    _ ≤ ∑ i ∈ u, κ * h i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp (hu hi)).2
    _ = κ * ∑ i ∈ u, h i := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hupper hκ.le

/-- If total deficit diverges and total influence is eventually bounded, then
for any fixed target deficit and any allowed positive influence there are
eventually suitable sets of coordinates. This is sufficient for an arbitrary
error tolerance in the mixed-moment limit. -/
theorem eventually_exists_coordinate_deletion_of_tendsto_atTop
    (F : Filter ℕ) (N : ℕ → ℕ) (h inf : (n : ℕ) → Fin (N n) → ℝ)
    (hh0 : ∀ n i, 0 ≤ h n i) (hh1 : ∀ n i, h n i ≤ 1)
    (hi0 : ∀ n i, 0 ≤ inf n i)
    (hescape : Tendsto (fun n => ∑ i, h n i) F atTop)
    (B : ℝ) (hbudget : ∀ᶠ n in F, (∑ i, inf n i) ≤ B)
    (t ε : ℝ) (ht : 0 ≤ t) (hε : 0 < ε) :
    ∀ᶠ n in F, ∃ u : Finset (Fin (N n)),
      t ≤ ∑ i ∈ u, h n i ∧ (∑ i ∈ u, inf n i) ≤ ε := by
  let κ := ε / (t + 1)
  have hκ : 0 < κ := div_pos hε (by linarith)
  have hsmall : κ * (t + 1) = ε := div_mul_cancel₀ _ (by linarith)
  filter_upwards [hbudget, tendsto_atTop.1 hescape ((κ * t + B) / κ)] with n hn hn'
  obtain ⟨u, _, hlo, _, hhi⟩ := exists_subset_large_deficit_small_influence
    Finset.univ (h n) (inf n) t κ B (fun i _ => hh0 n i) (fun i _ => hh1 n i)
    (fun i _ => hi0 n i) ht hκ hn (by
      simpa only [mul_comm κ] using (div_le_iff₀ hκ).mp hn')
  exact ⟨u, hlo, hhi.trans_eq hsmall⟩


/-- The selected coordinates' phase factors from a bounded test on the
remaining coordinates. Weights are originally probabilities; only the
normalization on the remaining coordinates is needed for the estimate. -/
theorem norm_independent_phase_test_le {X Y : Type*}
    (s : Finset X) (t : Finset Y) (wx : X → ℝ) (wy : Y → ℝ)
    (zx : X → ℂ) (zy fn : Y → ℂ)
    (hy0 : ∀ j ∈ t, 0 ≤ wy j) (hy1 : ∑ j ∈ t, wy j = 1)
    (hzy : ∀ j ∈ t, ‖zy j‖ ≤ 1) (hfn : ∀ j ∈ t, ‖fn j‖ ≤ 1) :
    ‖∑ i ∈ s, ∑ j ∈ t, ((wx i : ℂ) * zx i) * ((wy j : ℂ) * zy j * fn j)‖ ≤
      ‖∑ i ∈ s, (wx i : ℂ) * zx i‖ := by
  have hfac :
      (∑ i ∈ s, ∑ j ∈ t, ((wx i : ℂ) * zx i) * ((wy j : ℂ) * zy j * fn j)) =
      (∑ i ∈ s, ((wx i : ℂ) * zx i)) * (∑ j ∈ t, ((wy j : ℂ) * zy j * fn j)) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hfac, norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  calc
    _ ≤ ∑ j ∈ t, ‖((wy j : ℂ) * zy j * fn j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ t, wy j := by
      apply Finset.sum_le_sum
      intro j hj
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hy0 j hj)]
      exact (mul_le_of_le_one_right (mul_nonneg (hy0 j hj) (norm_nonneg _)) (hfn j hj)).trans
        (mul_le_of_le_one_right (hy0 j hj) (hzy j hj))
    _ = 1 := hy1

/-- Converts a finite deletion bound into a zero mixed-moment limit. This
isolates the filter argument; the finite bound is the separate Lipschitz
projection estimate plus independent product phase decay. -/
theorem tendsto_zero_of_coordinate_deletion_bound
    (F : Filter ℕ) (N : ℕ → ℕ) (h inf : (n : ℕ) → Fin (N n) → ℝ)
    (hh0 : ∀ n i, 0 ≤ h n i) (hh1 : ∀ n i, h n i ≤ 1)
    (hi0 : ∀ n i, 0 ≤ inf n i)
    (hescape : Tendsto (fun n => ∑ i, h n i) F atTop)
    (B : ℝ) (hbudget : ∀ᶠ n in F, (∑ i, inf n i) ≤ B)
    (M : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n (u : Finset (Fin (N n))), ‖M n‖ ≤
      C * Real.sqrt (∑ i ∈ u, inf n i) + Real.exp (-(∑ i ∈ u, h n i))) :
    Tendsto M F (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun tol htol => ?_
  have hexp : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have he := Metric.tendsto_nhds.1 hexp (tol / 2) (by linarith)
  obtain ⟨T, hT⟩ := eventually_atTop.1 he
  let t := max 0 T
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht : Real.exp (-t) < tol / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (Real.exp_pos _).le] using hT t (le_max_right _ _)
  let q := tol / (2 * (C + 1))
  have hq : 0 < q := div_pos htol (by positivity)
  have hqC : C * q ≤ tol / 2 := by
    calc
      _ ≤ (C + 1) * q := mul_le_mul_of_nonneg_right (by linarith) hq.le
      _ = tol / 2 := by
        dsimp [q]
        field_simp
  filter_upwards [eventually_exists_coordinate_deletion_of_tendsto_atTop F N h inf
    hh0 hh1 hi0 hescape B hbudget t (q ^ 2) ht0 (sq_pos_of_pos hq)] with n hn
  obtain ⟨u, hu₁, hu₂⟩ := hn
  rw [dist_zero_right]
  refine (hbound n u).trans_lt ?_
  have hsu : Real.sqrt (∑ i ∈ u, inf n i) ≤ q := by
    rw [← Real.sqrt_sq hq.le]
    exact Real.sqrt_le_sqrt hu₂
  have h₁ := (mul_le_mul_of_nonneg_left hsu hC).trans hqC
  have h₂ : Real.exp (-(∑ i ∈ u, h n i)) < tol / 2 :=
    (Real.exp_le_exp.mpr (neg_le_neg hu₁)).trans_lt ht
  linarith


end Green17
