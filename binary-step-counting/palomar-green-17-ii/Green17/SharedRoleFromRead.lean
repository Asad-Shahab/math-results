module
public import Green17.SharedRoleCompletion

public section
open Filter MeasureTheory
open scoped Topology
namespace Green17.SymmetricChaos

variable {Ω Ξ J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable (ν : Measure Ω) (μ : Measure Ξ)
variable (j₀ : J) (read : J → Ω → Ξ)
variable (hread : ∀ j, MeasurePreserving (read j) ν μ)
include j₀

/-- Measurable formulas shared across the role observations give a common
marginal L² limit without independently choosing versions for each role. -/
theorem exists_role_L2_of_common_formulas
    (f : ℕ → Ξ → ℝ) (hf : ∀ n, Measurable (f n))
    (v : J → ℕ → (Ω →₂[ν] ℝ)) (z : J → Ω →₂[ν] ℝ)
    (hv : ∀ j n, (v j n : Ω → ℝ) =ᵐ[ν] f n ∘ read j)
    (hz : ∀ j, Tendsto (v j) atTop (𝓝 (z j))) :
    ∃ p : Ξ →₂[μ] ℝ, ∀ j,
      z j = Lp.compMeasurePreserving (read j) (hread j) p := by
  have hL (n : ℕ) : MemLp (f n) 2 μ := by
    rw [← (hread j₀).map_eq]
    exact (memLp_map_measure_iff (hf n).aestronglyMeasurable (hread j₀).aemeasurable).2
      ((memLp_congr_ae (hv j₀ n)).mp (Lp.memLp _))
  let p n := (hL n).toLp (f n)
  have hp (j : J) (n : ℕ) :
      Lp.compMeasurePreserving (read j) (hread j) (p n) = v j n := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving (p n) (hread j)).trans
      (((hread j).quasiMeasurePreserving.ae_eq_comp (hL n).coeFn_toLp).trans (hv j n).symm)
  obtain ⟨P,_,hP⟩ := exists_shared_role_L2_completion j₀ read hread p z (fun j => by
    simp_rw [hp]
    exact hz j)
  exact ⟨P,hP⟩

#print axioms exists_role_L2_of_common_formulas
end Green17.SymmetricChaos
