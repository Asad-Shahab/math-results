module
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

public section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace Green17.SymmetricChaos

variable {Ω Ξ J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {ν : Measure Ω} {μ : Measure Ξ}

theorem exists_shared_role_L2_completion (j₀ : J) (f : J → Ω → Ξ)
    (hf : ∀ j, MeasurePreserving (f j) ν μ)
    (p : ℕ → (Ξ →₂[μ] ℝ)) (q : J → (Ω →₂[ν] ℝ))
    (h : ∀ j, Tendsto (fun n => Lp.compMeasurePreserving (f j) (hf j) (p n))
      atTop (𝓝 (q j))) :
    ∃ P : Ξ →₂[μ] ℝ, Tendsto p atTop (𝓝 P) ∧
      ∀ j, q j = Lp.compMeasurePreserving (f j) (hf j) P := by
  have hiso (j : J) : Isometry (Lp.compMeasurePreserving (f j) (hf j) :
      (Ξ →₂[μ] ℝ) → (Ω →₂[ν] ℝ)) := Lp.isometry_compMeasurePreserving (hf j)
  have hc : CauchySeq p := by
    have hd := (h j₀).cauchySeq
    rw [Metric.cauchySeq_iff] at hd ⊢
    intro ε hε
    obtain ⟨N,hN⟩ := hd ε hε
    refine ⟨N,fun m hm n hn => ?_⟩
    rw [← (hiso j₀).dist_eq (p m) (p n)]
    exact hN m hm n hn
  obtain ⟨P,hP⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨P,hP,fun j => tendsto_nhds_unique (h j)
    ((hiso j).continuous.continuousAt.tendsto.comp hP)⟩

#print axioms exists_shared_role_L2_completion
end Green17.SymmetricChaos
