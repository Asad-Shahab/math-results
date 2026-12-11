module
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.FinCases

/-! A prefix-to-full same-set hitting theorem. The explicit conditional
law hypothesis is the place where joint prefix/tail independence is used. -/
public section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Green17
namespace PrefixHitting

theorem measureReal_three_accepts_pos {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (B D₀ D₁ D₂ : Set Ω)
    (hB : 0 < ν.real B)
    (h₀ : ν.real (B \ D₀) ≤ ν.real B / 4)
    (h₁ : ν.real (B \ D₁) ≤ ν.real B / 4)
    (h₂ : ν.real (B \ D₂) ≤ ν.real B / 4) :
    0 < ν.real (D₀ ∩ D₁ ∩ D₂) := by
  let A := D₀ ∩ D₁ ∩ D₂
  let C := (B \ D₀) ∪ (B \ D₁) ∪ (B \ D₂)
  have hsub : B ⊆ A ∪ C := by
    intro x hx
    by_cases h0 : x ∈ D₀
    · by_cases h1 : x ∈ D₁
      · by_cases h2 : x ∈ D₂
        · exact Or.inl ⟨⟨h0,h1⟩,h2⟩
        · exact Or.inr (Or.inr ⟨hx,h2⟩)
      · exact Or.inr (Or.inl (Or.inr ⟨hx,h1⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨hx,h0⟩))
  have hu := (measureReal_mono (μ := ν) hsub (measure_ne_top ν _)).trans (measureReal_union_le (μ := ν) A C)
  have hc := (measureReal_union_le (μ := ν) ((B \ D₀) ∪ (B \ D₁)) (B \ D₂)).trans
    (add_le_add_left (measureReal_union_le (μ := ν) (B \ D₀) (B \ D₁)) _)
  change 0 < ν.real A
  change ν.real C ≤ _ at hc
  linarith

/-- Some prefix puts positive mass on points whose marginal conditional
failure probability for D is at most 1/4. -/
theorem exists_positive_good_prefix {A : Type*} [m : MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m) (hℱ : (⨆ n, ℱ n) = m)
    (D : Set A) (hD : MeasurableSet D) (hpos : 0 < μ D) :
    ∃ n, 0 < μ {x | (μ[Dᶜ.indicator (fun _ => (1:ℝ)) | ℱ n]) x ≤ 1/4} := by
  let f := Dᶜ.indicator (fun _ : A => (1:ℝ))
  have hfi : Integrable f μ := (integrable_const _).indicator hD.compl
  have hfm : StronglyMeasurable[⨆ n, ℱ n] f := by
    rw [hℱ]
    exact stronglyMeasurable_const.indicator hD.compl
  have hlim := hfi.tendsto_ae_condExp hfm
  let G (n : ℕ) : Set A := {x | (μ[f | ℱ n]) x ≤ 1/4}
  have hev : ∀ᵐ x ∂μ, x ∈ D → x ∈ ⋃ n, G n := by
    filter_upwards [hlim] with x h
    intro hx
    have hfx : f x = 0 := Set.indicator_of_notMem (by simpa using hx) _
    rw [hfx] at h
    have ht : ∀ᶠ n in atTop, (μ[f | ℱ n]) x < 1/4 :=
      h.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨n,hn⟩ := ht.exists
    exact mem_iUnion.mpr ⟨n,hn.le⟩
  have H := measure_mono_ae hev
  exact exists_measure_pos_of_not_measure_iUnion_null (hpos.trans_le H).ne'

/-- Hitting survives the passage from exhausting marginal prefixes to the
full system when conditioning on the *joint* prefix gives the unchanged
marginal conditional acceptance for each role. -/
theorem sameSetHit_of_prefix_conditionals
    {A Ω : Type*} [mA : MeasurableSpace A] [mΩ : MeasurableSpace Ω]
    (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (F : Filtration ℕ mA) (J : Filtration ℕ mΩ) (hF : (⨆ n, F n) = mA)
    (X : Fin 3 → Ω → A)
    (hXm : ∀ j, Measurable (X j))
    (hPrefixM : ∀ n j, @Measurable Ω A (J n) (F n) (X j))
    (hPrefixHit : ∀ n B, MeasurableSet[F n] B → 0 < μ B →
      0 < ν (X 0 ⁻¹' B ∩ X 1 ⁻¹' B ∩ X 2 ⁻¹' B))
    (D : Set A) (hD : MeasurableSet D) (hDpos : 0 < μ D)
    (hCond : ∀ n j,
      (ν[(X j ⁻¹' Dᶜ).indicator (fun _ => (1:ℝ)) | J n]) =ᵐ[ν]
        fun x => (μ[Dᶜ.indicator (fun _ => (1:ℝ)) | F n]) (X j x)) :
    0 < ν (X 0 ⁻¹' D ∩ X 1 ⁻¹' D ∩ X 2 ⁻¹' D) := by
  obtain ⟨n,hn⟩ := exists_positive_good_prefix μ F hF D hD hDpos
  let f := Dᶜ.indicator (fun _ : A => (1:ℝ))
  let S : Set A := {x | (μ[f | F n]) x ≤ 1/4}
  have hS : MeasurableSet[F n] S := by
    have hm : @Measurable A ℝ (F n) _ (μ[f | F n]) := stronglyMeasurable_condExp.measurable
    exact hm measurableSet_Iic
  let B := X 0 ⁻¹' S ∩ X 1 ⁻¹' S ∩ X 2 ⁻¹' S
  have hB : MeasurableSet[J n] B :=
    ((hPrefixM n 0 hS).inter (hPrefixM n 1 hS)).inter (hPrefixM n 2 hS)
  have hBp : 0 < ν.real B := ENNReal.toReal_pos (hPrefixHit n S hS hn).ne' (measure_ne_top ν B)
  have hfail (j : Fin 3) : ν.real (B \ (X j ⁻¹' D)) ≤ ν.real B/4 := by
    let U := X j ⁻¹' Dᶜ
    have hU : MeasurableSet U := hXm j hD.compl
    let b := U.indicator (fun _ : Ω => (1:ℝ))
    have hbi : Integrable b ν := (integrable_const _).indicator hU
    have hSimp : ∫ x in B, b x ∂ν = ν.real (B \ (X j ⁻¹' D)) := by
      rw [integral_indicator hU, setIntegral_const, smul_eq_mul, mul_one, measureReal_restrict_apply hU]
      congr 1
      ext x
      simp [U, and_comm]
    rw [← hSimp, ← setIntegral_condExp (J.le n) hbi hB]
    have hae : ∀ᵐ x ∂ν.restrict B, (ν[b | J n]) x ≤ (1/4 : ℝ) := by
      rw [ae_restrict_iff' (J.le n B hB)]
      filter_upwards [hCond n j] with x hx
      intro hxB
      rw [hx]
      have hxS : X j x ∈ S := by
        fin_cases j
        · exact hxB.1.1
        · exact hxB.1.2
        · exact hxB.2
      exact hxS
    have H := integral_mono_ae integrable_condExp.integrableOn (integrable_const _) hae
    rw [setIntegral_const, smul_eq_mul] at H
    exact H.trans_eq (by ring)
  have hp := measureReal_three_accepts_pos ν B (X 0 ⁻¹' D) (X 1 ⁻¹' D) (X 2 ⁻¹' D)
    hBp (hfail 0) (hfail 1) (hfail 2)
  exact ENNReal.toReal_pos_iff.mp hp |>.1

#print axioms sameSetHit_of_prefix_conditionals
end PrefixHitting
end Green17
