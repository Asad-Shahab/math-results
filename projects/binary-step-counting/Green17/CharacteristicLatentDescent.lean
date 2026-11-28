module
public import Green17.CharacteristicModelReconstruction
public import Mathlib.MeasureTheory.Function.FactorsThrough

/-! The reconstructed characteristic representative does not depend on the mark. -/
public section
open scoped Topology
namespace Green17.CharacteristicModel
open MeasureTheory Filter Set

variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]

/-- If every level label factors through the unmarked latent coordinates,
the limiting conditional-expectation representative does too, with a
pointwise unit interval range on the latent space. -/
theorem reconstruction_factors_latent {Y : ℕ → Type*} [∀ k, MeasurableSpace (Y k)]
    (μ : Measure Ω) [IsFiniteMeasure μ] (mark : Set Ω) (hmark : MeasurableSet mark)
    (d : Ω → Z) (b : ∀ k, Z → Y k) (hb : ∀ k, Measurable (b k))
    (a : ∀ k, Ω → Y k) (ha : ∀ k, Measurable (a k)) (hfac : ∀ k x, a k x = b k (d x))
    (π : ∀ k, Y (k+1) → Y k) (hπ : ∀ k, Measurable (π k))
    (hcoh : ∀ k x, π k (a (k+1) x) = a k x) :
    let ℱ := labelFiltration a ha π hπ hcoh
    let G := μ[mark.indicator (fun _ => (1 : ℝ)) | ⨆ k, ℱ k]
    ∃ F : Z → ℝ, Measurable F ∧ (∀ z, 0 ≤ F z ∧ F z ≤ 1) ∧ G =ᵐ[μ] F ∘ d := by
  dsimp only
  let ℱ := labelFiltration a ha π hπ hcoh
  let g := mark.indicator (fun _ => (1 : ℝ))
  let G := μ[g | ⨆ k, ℱ k]
  have hsmall : (⨆ k, ℱ k) ≤ mZ.comap d := by
    apply iSup_le
    intro k
    change (inferInstance : MeasurableSpace (Y k)).comap (a k) ≤ _
    rw [show a k = b k ∘ d from funext (hfac k),← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (hb k).comap_le
  have hG : StronglyMeasurable[mZ.comap d] G := stronglyMeasurable_condExp.mono hsmall
  obtain ⟨F,hF,heq⟩ := hG.exists_eq_measurable_comp
  let F' (z : Z) := min 1 (max 0 (F z))
  refine ⟨F', (measurable_const.min (measurable_const.max hF.measurable)),?_,?_⟩
  · intro z
    exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
  · have hg : Integrable g μ := (integrable_const _).indicator hmark
    have h0 : ∀ᵐ x ∂μ, 0 ≤ g x := .of_forall fun x => by by_cases h : x ∈ mark <;> simp [g,h]
    have h1 : ∀ᵐ x ∂μ, g x ≤ 1 := .of_forall fun x => by by_cases h : x ∈ mark <;> simp [g,h]
    have H := condExp_mem_unit μ g (iSup_le fun k => ℱ.le k) hg h0 h1
    filter_upwards [H] with x hx
    have hh : G x = F (d x) := congrFun heq x
    change 0 ≤ G x ∧ G x ≤ 1 at hx
    rw [hh] at hx
    change G x = F' (d x)
    simp [F',hh,max_eq_right hx.1,min_eq_right hx.2]

/-- Full reconstruction on the unmarked latent space. The mark is only used
to define the finite means and their common density; no mark remains in the
limiting three-role integrand. -/
theorem nested_latent_three_role_limit {Θ : Type*} [MeasurableSpace Θ] {Y : ℕ → Type*}
    [∀ k, Fintype (Y k)] [∀ k, MeasurableSpace (Y k)] [∀ k, MeasurableSingletonClass (Y k)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    (mark : Set Ω) (hmark : MeasurableSet mark) (d : Ω → Z) (hd : Measurable d)
    (a : ∀ k, Ω → Y k) (ha : ∀ k, Measurable (a k))
    (b : ∀ k, Z → Y k) (hb : ∀ k, Measurable (b k)) (hfac : ∀ k x, a k x = b k (d x))
    (π : ∀ k, Y (k+1) → Y k) (hπ : ∀ k, Measurable (π k))
    (hcoh : ∀ k x, π k (a (k+1) x) = a k x)
    (r₀ r₁ r₂ : Θ → Ω) (hr₀ : Measurable r₀) (hr₁ : Measurable r₁) (hr₂ : Measurable r₂)
    (hm₀ : ν.map r₀ = μ) (hm₁ : ν.map r₁ = μ) (hm₂ : ν.map r₂ = μ) :
    ∃ F : Z → ℝ, Measurable F ∧ (∀ z, 0 ≤ F z ∧ F z ≤ 1) ∧
      (∫ z, F z ∂μ.map d) = μ.real mark ∧
      Tendsto (fun k => ∫ x, modelCellMean μ (a k) mark (a k (r₀ x)) *
        modelCellMean μ (a k) mark (a k (r₁ x)) * modelCellMean μ (a k) mark (a k (r₂ x)) ∂ν)
        atTop (𝓝 (∫ x, F (d (r₀ x)) * F (d (r₁ x)) * F (d (r₂ x)) ∂ν)) := by
  obtain ⟨_,_,hI,hL⟩ := nested_modelCellMean_three_role_limit μ ν mark hmark a ha π hπ hcoh
    r₀ r₁ r₂ hr₀ hr₁ hr₂ hm₀ hm₁ hm₂
  obtain ⟨F,hF,hF01,he⟩ := reconstruction_factors_latent μ mark hmark d b hb a ha hfac π hπ hcoh
  refine ⟨F,hF,hF01,?_,?_⟩
  · rw [integral_map_of_stronglyMeasurable hd hF.stronglyMeasurable]
    exact (integral_congr_ae he.symm).trans hI
  · let ℱ := labelFiltration a ha π hπ hcoh
    let G := μ[mark.indicator (fun _ => (1 : ℝ)) | ⨆ k, ℱ k]
    have hEq : (∫ x, F (d (r₀ x)) * F (d (r₁ x)) * F (d (r₂ x)) ∂ν) =
        (∫ x, G (r₀ x) * G (r₁ x) * G (r₂ x) ∂ν) := by
      apply integral_congr_ae
      have pull {r : Θ → Ω} (hr : Measurable r) (hm : ν.map r = μ) :
          ∀ᵐ x ∂ν, G (r x) = F (d (r x)) := by
        have hprev : ∀ᵐ y ∂ν.map r, G y = F (d y) := by rw [hm]; exact he
        exact ae_of_ae_map hr.aemeasurable hprev
      filter_upwards [pull hr₀ hm₀,pull hr₁ hm₁,pull hr₂ hm₂] with x hA hB hC
      rw [← hA,← hB,← hC]
    rw [hEq]
    exact hL

#print axioms nested_latent_three_role_limit
#print axioms reconstruction_factors_latent
end Green17.CharacteristicModel
