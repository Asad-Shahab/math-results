module
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Small-ball bounds for the Gaussian projection used in the qualitative
BKLM VI §7.3 hash argument. -/
public section
open MeasureTheory Set
open scoped ENNReal NNReal Real

namespace Green17
namespace GaussianHash

open ProbabilityTheory

theorem pdf_le_peak (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal μ v x ≤ (√(2 * Real.pi * (v : ℝ)))⁻¹ := by
  rw [gaussianPDFReal_def]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

/-- The mass of any interval is bounded by its length times the maximum Gaussian density. -/
theorem gaussian_interval_le (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ}
    (hab : a ≤ b) :
    gaussianReal μ v (Icc a b) ≤ ENNReal.ofReal ((b-a) / √(2 * Real.pi * (v : ℝ))) := by
  let s := Icc a b
  let C := (√(2 * Real.pi * (v : ℝ)))⁻¹
  rw [gaussianReal_apply_eq_integral _ hv]
  apply ENNReal.ofReal_le_ofReal
  have hint : IntegrableOn (fun _ : ℝ => C) s :=
    integrableOn_const (by simp [s, Real.volume_Icc])
  calc
    _ ≤ ∫ _ : ℝ in s, C :=
      integral_mono (integrable_gaussianPDFReal _ _).restrict hint (pdf_le_peak μ v)
    _ = _ := by
      rw [integral_const, Measure.real_def, Measure.restrict_apply_univ]
      simp only [s, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
        smul_eq_mul, C, div_eq_mul_inv]

theorem gaussian_abs_le (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (W : ℝ) (hW : 0 ≤ W) :
    gaussianReal μ v {x | |x| ≤ W} ≤
      ENNReal.ofReal (2*W / √(2 * Real.pi * (v : ℝ))) := by
  have hset : {x : ℝ | |x| ≤ W} = Icc (-W) W := by
    ext x
    change |x| ≤ W ↔ -W ≤ x ∧ x ≤ W
    exact abs_le
  rw [hset]
  have eq : W - -W = 2*W := by ring
  simpa only [eq] using gaussian_interval_le μ hv (show -W ≤ W by linarith)

/-- Equal integer cells force nearby reals. The offset is arbitrary. -/
theorem same_floor_abs_sub_lt_one {a b off : ℝ}
    (h : ⌊a+off⌋ = ⌊b+off⌋) : |a-b| < 1 := by
  have ha₁ := Int.floor_le (a+off)
  have ha₂ := Int.lt_floor_add_one (a+off)
  have hb₁ := Int.floor_le (b+off)
  have hb₂ := Int.lt_floor_add_one (b+off)
  rw [h] at ha₁ ha₂
  rw [abs_lt]
  constructor <;> linarith

/-- Equal hash buckets force the scaled projection distance below their width. -/
theorem same_floor_scaled_abs_sub_lt {a b off W : ℝ} (hW : 0 < W)
    (h : ⌊a/W+off⌋ = ⌊b/W+off⌋) : |a-b| < W := by
  have h' := same_floor_abs_sub_lt_one h
  rw [← sub_div, abs_div, abs_of_pos hW, div_lt_iff₀ hW, one_mul] at h'
  exact h'


section Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- One linear projection of the finite-dimensional standard Gaussian is an
ordinary scalar Gaussian, with variance equal to the squared direction norm. -/
theorem map_stdGaussian_inner (x : E) :
    (stdGaussian E).map (innerSL ℝ x) = gaussianReal 0 (‖x‖^2).toNNReal := by
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm]

theorem stdGaussian_abs_inner_le (x : E) (hx : x ≠ 0) (W : ℝ) (hW : 0 ≤ W) :
    stdGaussian E {g | |(innerSL ℝ x) g| ≤ W} ≤
      ENNReal.ofReal (2*W / (√(2 * Real.pi) * ‖x‖)) := by
  let L := innerSL ℝ x
  let s : Set ℝ := {y | |y| ≤ W}
  have hs : MeasurableSet s := by
    change MeasurableSet ((fun y : ℝ => |y|) ⁻¹' Iic W)
    exact continuous_abs.measurable measurableSet_Iic
  have hp : 0 < ‖x‖^2 := pow_pos (norm_pos_iff.mpr hx) _
  have hv : (‖x‖^2).toNNReal ≠ 0 := by
    intro he
    have e := congrArg (fun z : ℝ≥0 => (z : ℝ)) he
    simp [hp.le] at e
    exact hx e
  have hmap : (stdGaussian E).map L s = stdGaussian E {g | |L g| ≤ W} :=
    Measure.map_apply L.continuous.measurable hs
  rw [← hmap, map_stdGaussian_inner x]
  have H := gaussian_abs_le 0 hv W hW
  rw [Real.coe_toNNReal _ hp.le, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)] at H
  exact H

/-- The Gaussian far hash collision estimate, for any offset (hence in
particular both half-cell shifts). -/
theorem stdGaussian_hash_collision_le (x y : E) (W off : ℝ)
    (hW : 0 < W) (hxy : x ≠ y) :
    stdGaussian E {g | ⌊(innerSL ℝ x) g/W+off⌋ = ⌊(innerSL ℝ y) g/W+off⌋} ≤
      ENNReal.ofReal (2*W / (√(2 * Real.pi) * ‖x-y‖)) := by
  refine (measure_mono ?_).trans (stdGaussian_abs_inner_le (x-y) (sub_ne_zero.mpr hxy) W hW.le)
  intro g hg
  change ⌊(innerSL ℝ x) g/W+off⌋ = ⌊(innerSL ℝ y) g/W+off⌋ at hg
  change |(innerSL ℝ (x-y)) g| ≤ W
  rw [map_sub, sub_apply]
  exact (same_floor_scaled_abs_sub_lt hW hg).le


/-- Uniform form for every pair at distance at least R. -/
theorem stdGaussian_hash_far_collision_le (x y : E) (W off R : ℝ)
    (hW : 0 < W) (hR : 0 < R) (hxy : R ≤ ‖x-y‖) :
    stdGaussian E {g | ⌊(innerSL ℝ x) g/W+off⌋ = ⌊(innerSL ℝ y) g/W+off⌋} ≤
      ENNReal.ofReal (2*W / (√(2 * Real.pi) * R)) := by
  have hne : x ≠ y := by
    intro h
    simp [h] at hxy
    exact hR.not_ge hxy
  refine (stdGaussian_hash_collision_le x y W off hW hne).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left hxy (by positivity)

end Projection

end GaussianHash
end Green17

#print axioms Green17.GaussianHash.gaussian_interval_le
#print axioms Green17.GaussianHash.stdGaussian_hash_far_collision_le

