module
public import Green17.GaussianFrequency
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

public section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace Green17

theorem smoothPhase_sub_norm_le (t x y : ℝ) :
    ‖smoothPhase t x - smoothPhase t y‖ ≤ ‖t‖ * ‖x - y‖ := by
  have h : smoothPhase t x = smoothPhase t (x-y) * smoothPhase t y := by
    unfold smoothPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h, ← sub_one_mul, norm_mul, smoothPhase_norm, mul_one, ← norm_mul]
  unfold smoothPhase
  rw [← Complex.ofReal_mul, mul_comm _ Complex.I]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem lp2_integral_norm_le (f : Ω →₂[μ] ℝ) : (∫ x, ‖f x‖ ∂μ) ≤ ‖f‖ := by
  have hf := Lp.memLp f
  rw [integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable, Lp.norm_def,
    ← eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2))

theorem integrable_smoothPhase_comp {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (t : ℝ) :
    Integrable (fun x => smoothPhase t (f x)) μ := by
  refine (integrable_const (1:ℝ)).mono ?_ (.of_forall fun x => by rw [smoothPhase_norm]; norm_num)
  have h : Continuous (smoothPhase t) := by unfold smoothPhase; fun_prop
  exact h.comp_aestronglyMeasurable hf

theorem norm_integral_smoothPhase_sub_le (t : ℝ) (f g : Ω →₂[μ] ℝ) :
    ‖(∫ x, smoothPhase t (f x) ∂μ) - (∫ x, smoothPhase t (g x) ∂μ)‖ ≤ ‖t‖ * ‖f-g‖ := by
  rw [← integral_sub (integrable_smoothPhase_comp (Lp.aestronglyMeasurable f) t)
    (integrable_smoothPhase_comp (Lp.aestronglyMeasurable g) t)]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ x, ‖t‖ * ‖(f-g) x‖ ∂μ := by
      refine integral_mono_ae
        ((integrable_smoothPhase_comp (Lp.aestronglyMeasurable f) t).sub
          (integrable_smoothPhase_comp (Lp.aestronglyMeasurable g) t)).norm
        (((Lp.memLp (f-g)).integrable (by norm_num)).norm.const_mul ‖t‖) ?_
      filter_upwards [Lp.coeFn_sub f g] with x hx
      rw [hx]
      exact smoothPhase_sub_norm_le t _ _
    _ = ‖t‖ * (∫ x, ‖(f-g) x‖ ∂μ) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (lp2_integral_norm_le (f-g)) (norm_nonneg _)

#print axioms norm_integral_smoothPhase_sub_le
end Green17
