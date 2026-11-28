module
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Analysis.Real.Sqrt

public section
open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace
namespace Green17.PhaseHaar

/-- Lévy upward for the actual L² projections along an exhausting prefix.
Fatou plus the upper norm bound gives norm convergence without truncation. -/
theorem tendsto_condExpL2_exhausting {Ω : Type*} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ m)
    (hF : (⨆ n, F n) = m) (g : Ω → ℝ) (hg : StronglyMeasurable g) (h2 : MemLp g 2 μ) :
    Tendsto (fun n => (condExpL2 ℝ ℝ (F.le n) (h2.toLp g) : Ω →₂[μ] ℝ))
      atTop (𝓝 (h2.toLp g)) := by
  let f := h2.toLp g
  let P (n : ℕ) : Ω →₂[μ] ℝ := condExpL2 ℝ ℝ (F.le n) f
  have hga : StronglyMeasurable[⨆ n, F n] g := by rw [hF]; exact hg
  have hge : ∀ᵐ x ∂μ, Tendsto (fun n => (μ[g | F n]) x) atTop (𝓝 (g x)) :=
    (h2.integrable one_le_two).tendsto_ae_condExp hga
  have hp : ∀ᵐ x ∂μ, ∀ n, P n x = (μ[g | F n]) x := by
    simp only [ae_all_iff]
    exact fun n => h2.condExpL2_ae_eq_condExp (F.le n)
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => P n x) atTop (𝓝 (f x)) := by
    filter_upwards [hp,hge,h2.coeFn_toLp] with x hx hy hz
    change f x = g x at hz
    simpa only [hx,hz] using hy
  have hFatou : eLpNorm f 2 μ ≤ atTop.liminf (fun n => eLpNorm (P n) 2 μ) :=
    Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (Lp.memLp (P n)).aestronglyMeasurable)
      f (Lp.memLp f).aestronglyMeasurable ht
  have hNormE : Tendsto (fun n => eLpNorm (P n) 2 μ) atTop (𝓝 (eLpNorm f 2 μ)) :=
    tendsto_of_le_liminf_of_limsup_le hFatou
      (Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => eLpNorm_condExpL2_le (F.le n) f))
  have hNorm : Tendsto (fun n => ‖P n‖) atTop (𝓝 ‖f‖) := by
    simpa only [Lp.norm_def, Function.comp_def] using
      (ENNReal.tendsto_toReal (Lp.eLpNorm_ne_top f)).comp hNormE
  have he (n : ℕ) : ‖f - P n‖ ^ 2 = ‖f‖ ^ 2 - ‖P n‖ ^ 2 := by
    have hi : ⟪f - P n, P n⟫_ℝ = 0 := by
      rw [inner_sub_left,inner_condExpL2_eq_inner_fun (F.le n) f _
        (aestronglyMeasurable_condExpL2 (𝕜 := ℝ) (F.le n) f),sub_self]
    have he' := norm_add_sq_eq_norm_sq_add_norm_sq_real hi
    rw [sub_add_cancel] at he'
    nlinarith
  have hz : Tendsto (fun n => ‖f - P n‖ ^ 2) atTop (𝓝 0) := by
    have h : Tendsto (fun n => ‖f‖ ^ 2 - ‖P n‖ ^ 2) atTop (𝓝 (‖f‖ ^ 2 - ‖f‖ ^ 2)) :=
      (tendsto_const_nhds (x := ‖f‖ ^ 2)).sub (hNorm.pow 2)
    rw [sub_self] at h
    simpa only [he] using h
  have hz' : Tendsto (fun n => ‖f - P n‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hz)
  rw [tendsto_iff_dist_tendsto_zero]
  change Tendsto (fun n => dist (P n) f) atTop (𝓝 0)
  simpa only [dist_eq_norm, norm_sub_rev (P _) f] using hz'

#print axioms tendsto_condExpL2_exhausting
end Green17.PhaseHaar
