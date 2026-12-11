module
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Three-role product limit and exact density for the characteristic martingale. -/
public section
open scoped Topology
namespace Green17.CharacteristicModel
open Filter MeasureTheory

variable {Ω Θ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Θ]

theorem condExp_mem_unit (μ : Measure Ω) [IsFiniteMeasure μ] (g : Ω → ℝ)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (hg : Integrable g μ)
    (h0 : ∀ᵐ x ∂μ, 0 ≤ g x) (h1 : ∀ᵐ x ∂μ, g x ≤ 1) :
    ∀ᵐ x ∂μ, 0 ≤ μ[g | m] x ∧ μ[g | m] x ≤ 1 := by
  have H := condExp_mono (m := m) hg (integrable_const (1 : ℝ)) (show g ≤ᵐ[μ] fun _ => 1 from h1)
  rw [condExp_const hm] at H
  filter_upwards [condExp_nonneg (m := m) h0,H] with x hx hy
  exact ⟨hx,hy⟩

/-- For three roles with the same marginal, the characteristic martingale's
triple product converges in expectation, and the limit keeps the target density. -/
theorem martingale_three_role_limit (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Θ) [IsProbabilityMeasure ν] (g : Ω → ℝ)
    (ℱ : Filtration ℕ mΩ) (r₀ r₁ r₂ : Θ → Ω)
    (hr₀ : Measurable r₀) (hr₁ : Measurable r₁) (hr₂ : Measurable r₂)
    (hm₀ : ν.map r₀ = μ) (hm₁ : ν.map r₁ = μ) (hm₂ : ν.map r₂ = μ)
    (hg : Integrable g μ) (h0 : ∀ᵐ x ∂μ, 0 ≤ g x) (h1 : ∀ᵐ x ∂μ, g x ≤ 1) :
    let H k := μ[g | ℱ k]
    let G := μ[g | ⨆ k, ℱ k]
    (∀ᵐ x ∂μ, 0 ≤ G x ∧ G x ≤ 1) ∧
    (∫ x, G x ∂μ) = ∫ x, g x ∂μ ∧
    Tendsto (fun k => ∫ x, H k (r₀ x) * H k (r₁ x) * H k (r₂ x) ∂ν) atTop
      (𝓝 (∫ x, G (r₀ x) * G (r₁ x) * G (r₂ x) ∂ν)) := by
  dsimp only
  have hsup : (⨆ k, ℱ k) ≤ mΩ := iSup_le fun k => ℱ.le k
  refine ⟨condExp_mem_unit μ g hsup hg h0 h1,integral_condExp hsup,?_⟩
  let H k : Ω → ℝ := μ[g | ℱ k]
  let G : Ω → ℝ := μ[g | ⨆ k, ℱ k]
  have pull {r : Θ → Ω} (hr : Measurable r) (hm : ν.map r = μ)
      {P : Ω → Prop} (hP : ∀ᵐ x ∂μ, P x) : ∀ᵐ x ∂ν, P (r x) :=
    ae_of_ae_map hr.aemeasurable (hm ▸ hP)
  have hconv : ∀ᵐ x ∂μ, Tendsto (fun n => H n x) atTop (𝓝 (G x)) :=
    tendsto_ae_condExp (ℱ := ℱ) g
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro k
    have hs : StronglyMeasurable (H k) := stronglyMeasurable_condExp.mono (ℱ.le k)
    exact (((hs.measurable.comp hr₀).mul (hs.measurable.comp hr₁)).mul
      (hs.measurable.comp hr₂)).aestronglyMeasurable
  · exact integrable_const 1
  · intro k
    have hK : ∀ᵐ x ∂μ, 0 ≤ H k x ∧ H k x ≤ 1 := condExp_mem_unit μ g (ℱ.le k) hg h0 h1
    filter_upwards [pull hr₀ hm₀ hK,pull hr₁ hm₁ hK,pull hr₂ hm₂ hK] with x hA hB hC
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg hA.1 hB.1) hC.1)]
    exact (mul_le_of_le_one_right (mul_nonneg hA.1 hB.1) hC.2).trans
      ((mul_le_of_le_one_right hA.1 hB.2).trans hA.2)
  · filter_upwards [pull hr₀ hm₀ hconv,pull hr₁ hm₁ hconv,pull hr₂ hm₂ hconv] with x hA hB hC
    exact (hA.mul hB).mul hC

#print axioms martingale_three_role_limit
end Green17.CharacteristicModel
