module
public import Green17.CharacteristicModelCellMean

/-! Reconstruction of the characteristic function from nested marked finite tables. -/
public section
open scoped Topology BigOperators
namespace Green17.CharacteristicModel
open Filter Set MeasureTheory

variable {Ω Θ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Θ]

/-- The sigma algebras from deterministic predecessor maps form a filtration. -/
@[expose] def labelFiltration {Y : ℕ → Type*} [∀ k, MeasurableSpace (Y k)]
    (a : ∀ k, Ω → Y k) (ha : ∀ k, Measurable (a k))
    (π : ∀ k, Y (k+1) → Y k) (hπ : ∀ k, Measurable (π k))
    (hcoh : ∀ k x, π k (a (k+1) x) = a k x) : Filtration ℕ mΩ where
  seq k := MeasurableSpace.comap (a k) (inferInstance : MeasurableSpace (Y k))
  le' k := (ha k).comap_le
  mono' := monotone_nat_of_le_succ fun k => by
    have he : a k = π k ∘ a (k+1) := (funext (hcoh k)).symm
    conv_lhs => rw [he]
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (hπ k).comap_le

/-- Under the actual common law, the three-role products of finite table means
converge to those of a measurable [0,1]-valued characteristic representative
with exactly the original marked density. -/
theorem nested_modelCellMean_three_role_limit {Y : ℕ → Type*}
    [∀ k, Fintype (Y k)] [∀ k, MeasurableSpace (Y k)] [∀ k, MeasurableSingletonClass (Y k)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    (mark : Set Ω) (hmark : MeasurableSet mark)
    (a : ∀ k, Ω → Y k) (ha : ∀ k, Measurable (a k))
    (π : ∀ k, Y (k+1) → Y k) (hπ : ∀ k, Measurable (π k))
    (hcoh : ∀ k x, π k (a (k+1) x) = a k x)
    (r₀ r₁ r₂ : Θ → Ω) (hr₀ : Measurable r₀) (hr₁ : Measurable r₁) (hr₂ : Measurable r₂)
    (hm₀ : ν.map r₀ = μ) (hm₁ : ν.map r₁ = μ) (hm₂ : ν.map r₂ = μ) :
    let ℱ := labelFiltration a ha π hπ hcoh
    let G := μ[mark.indicator (fun _ => (1 : ℝ)) | ⨆ k, ℱ k]
    StronglyMeasurable[⨆ k, ℱ k] G ∧ (∀ᵐ x ∂μ, 0 ≤ G x ∧ G x ≤ 1) ∧
    (∫ x, G x ∂μ) = μ.real mark ∧
    Tendsto (fun k => ∫ x, modelCellMean μ (a k) mark (a k (r₀ x)) *
      modelCellMean μ (a k) mark (a k (r₁ x)) *
      modelCellMean μ (a k) mark (a k (r₂ x)) ∂ν) atTop
      (𝓝 (∫ x, G (r₀ x) * G (r₁ x) * G (r₂ x) ∂ν)) := by
  dsimp only
  let ℱ := labelFiltration a ha π hπ hcoh
  let g := mark.indicator (fun _ => (1 : ℝ))
  have hg : Integrable g μ := (integrable_const _).indicator hmark
  have h0 : ∀ᵐ x ∂μ, 0 ≤ g x := .of_forall fun x => by by_cases hx : x ∈ mark <;> simp [g,hx]
  have h1 : ∀ᵐ x ∂μ, g x ≤ 1 := .of_forall fun x => by by_cases hx : x ∈ mark <;> simp [g,hx]
  obtain ⟨hG,hInt,hLim⟩ := martingale_three_role_limit μ ν g ℱ r₀ r₁ r₂
    hr₀ hr₁ hr₂ hm₀ hm₁ hm₂ hg h0 h1
  refine ⟨stronglyMeasurable_condExp,hG,hInt.trans ?_,?_⟩
  · simp [g,integral_indicator_const _ hmark,smul_eq_mul]
  · apply hLim.congr
    intro k
    apply integral_congr_ae
    have H := modelCellMean_ae_eq_condExp μ (a k) (ha k) mark hmark
    have pull {r : Θ → Ω} (hr : Measurable r) (hm : ν.map r = μ) :
        ∀ᵐ x ∂ν, modelCellMean μ (a k) mark (a k (r x)) = μ[g | ℱ k] (r x) := by
      have hm' : ∀ᵐ y ∂ν.map r, modelCellMean μ (a k) mark (a k y) = μ[g | ℱ k] y := by
        rw [hm]
        exact H
      exact ae_of_ae_map hr.aemeasurable hm'
    filter_upwards [pull hr₀ hm₀,pull hr₁ hm₁,pull hr₂ hm₂] with x hA hB hC
    rw [← hA,← hB,← hC]

#print axioms nested_modelCellMean_three_role_limit
end Green17.CharacteristicModel
