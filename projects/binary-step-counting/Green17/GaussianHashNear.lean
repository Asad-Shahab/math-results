module
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Green17.ShiftedFloorHash
public import Mathlib.Tactic.Positivity

/-! The near Gaussian projection and two-shift collision lower bound. -/
public section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Real
namespace Green17
namespace GaussianHash

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The standard Gaussian projection has a Chebyshev tail at every positive radius. -/
theorem stdGaussian_inner_tail (x : E) (c : ℝ) (hc : 0 < c) :
    stdGaussian E {g | c ≤ |(innerSL ℝ x) g|} ≤
      ENNReal.ofReal (‖x‖^2 / c^2) := by
  have h := meas_ge_le_variance_div_sq
    (IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ x) 2 (by simp)) hc
  rw [variance_dual_stdGaussian, innerSL_apply_norm, integral_strongDual_stdGaussian] at h
  simpa only [sub_zero] using h

/-- If the direction norm is at most D, three quarters of projections lie
within twice the larger of D and 1. -/
theorem stdGaussian_inner_near (x : E) (D : ℝ) (hx : ‖x‖ ≤ D) :
    ENNReal.ofReal (3/4 : ℝ) ≤
      stdGaussian E {g | |(innerSL ℝ x) g| ≤ 2 * max 1 D} := by
  let c := 2 * max 1 D
  let s : Set E := {g | |(innerSL ℝ x) g| ≤ c}
  have hM : 0 < max 1 D := zero_lt_one.trans_le (le_max_left ..)
  have hc : 0 < c := mul_pos (by norm_num) hM
  have htail : stdGaussian E sᶜ ≤ ENNReal.ofReal (1/4 : ℝ) := by
    refine (measure_mono ?_).trans ((stdGaussian_inner_tail x c hc).trans ?_)
    · intro g hg
      change ¬ |(innerSL ℝ x) g| ≤ c at hg
      exact (lt_of_not_ge hg).le
    · apply ENNReal.ofReal_le_ofReal
      apply (div_le_iff₀ (sq_pos_of_pos hc)).2
      have hnorm := pow_le_pow_left₀ (norm_nonneg x) (hx.trans (le_max_right (1 : ℝ) D)) 2
      dsimp only [c]
      nlinarith
  have havg : (1 : ℝ≥0∞) ≤ stdGaussian E s + ENNReal.ofReal (1/4 : ℝ) := by
    calc
      _ = stdGaussian E (s ∪ sᶜ) := by simp
      _ ≤ stdGaussian E s + stdGaussian E sᶜ := measure_union_le _ _
      _ ≤ _ := add_le_add_right htail _
  change ENNReal.ofReal (3/4 : ℝ) ≤ stdGaussian E s
  apply ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (1/4 : ℝ)) ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  convert havg using 1
  norm_num

/-- For close endpoints, the sum of the collision masses of the two shifts
is at least 3/4, hence the average collision mass is at least 3/8. -/
theorem stdGaussian_near_collision_sum (x y : E) (D : ℝ) (hxy : ‖x-y‖ ≤ D) :
    let W := 8 * max 1 D
    let C := fun b : Bool => {g | ShiftedFloorHash.hash W b ((innerSL ℝ x) g) =
        ShiftedFloorHash.hash W b ((innerSL ℝ y) g)}
    ENNReal.ofReal (3/4 : ℝ) ≤ stdGaussian E (C false) + stdGaussian E (C true) := by
  dsimp only
  let W := 8 * max 1 D
  let C := fun b : Bool => {g | ShiftedFloorHash.hash W b ((innerSL ℝ x) g) =
    ShiftedFloorHash.hash W b ((innerSL ℝ y) g)}
  have hW : 0 < W := mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left ..))
  refine (stdGaussian_inner_near (x-y) D hxy).trans
    ((measure_mono (t := C false ∪ C true) ?_).trans (measure_union_le _ _))
  intro g hg
  change |(innerSL ℝ (x-y)) g| ≤ _ at hg
  rw [map_sub, sub_apply] at hg
  have hd : |(innerSL ℝ x) g - (innerSL ℝ y) g| ≤ W / 4 := by
    rw [show W / 4 = 2 * max 1 D by dsimp only [W]; ring]
    exact hg
  obtain ⟨b,hb⟩ := ShiftedFloorHash.exists_hash_eq_of_dist_le W _ _ hW hd
  cases b
  · exact Or.inl hb
  · exact Or.inr hb


omit [FiniteDimensional ℝ E] in
theorem measurable_projected_hash (x : E) (W : ℝ) (b : Bool) :
    Measurable (fun g => ShiftedFloorHash.hash W b ((innerSL ℝ x) g)) := by
  have floorMeas : Measurable (Int.floor : ℝ → ℤ) :=
    measurable_to_countable fun z => by
      simpa only [Int.preimage_floor_singleton] using measurableSet_Ico
  exact floorMeas.comp (by
    change Measurable fun g => (innerSL ℝ x) g / W + (if b then 1/2 else 0)
    exact ((innerSL ℝ x).continuous.measurable.div_const W).add_const _)

omit [FiniteDimensional ℝ E] in
theorem measurableSet_projected_collision (x y : E) (W : ℝ) (b : Bool) :
    MeasurableSet {g | ShiftedFloorHash.hash W b ((innerSL ℝ x) g) =
      ShiftedFloorHash.hash W b ((innerSL ℝ y) g)} :=
  measurableSet_eq_fun (measurable_projected_hash x W b) (measurable_projected_hash y W b)

theorem stdGaussian_near_collision_average (x y : E) (D : ℝ) (hxy : ‖x-y‖ ≤ D) :
    let W := 8 * max 1 D
    let C := fun b : Bool => {g | ShiftedFloorHash.hash W b ((innerSL ℝ x) g) =
        ShiftedFloorHash.hash W b ((innerSL ℝ y) g)}
    ENNReal.ofReal (3/8 : ℝ) ≤
      ENNReal.ofReal (1/2 : ℝ) * (stdGaussian E (C false) + stdGaussian E (C true)) := by
  dsimp only
  calc
    _ = ENNReal.ofReal (1/2 : ℝ) * ENNReal.ofReal (3/4 : ℝ) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    _ ≤ _ := by
      gcongr
      exact stdGaussian_near_collision_sum x y D hxy

#print axioms stdGaussian_inner_tail
#print axioms stdGaussian_near_collision_average
#print axioms stdGaussian_near_collision_sum
end GaussianHash
end Green17

