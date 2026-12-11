module
public import Green17.GaussianSeriesSupport
public import Green17.GaussianCoordinateRelabel

public section
open MeasureTheory Filter
open scoped Topology
namespace Green17.SymmetricChaos

theorem wickRestrictLp_exists_measurable_factor (Q : Set ℕ) (μ : Measure (ℕ → ℝ))
    (v : (ℕ → ℝ) →₂[μ] ℝ) (hv : v ∈ Set.range (wickRestrictLp Q μ)) :
    ∃ f : (Q → ℝ) → ℝ, Measurable f ∧
      (v : (ℕ → ℝ) → ℝ) =ᵐ[μ] f ∘ wickRestrict Q := by
  obtain ⟨z,rfl⟩ := hv
  let mp : MeasurePreserving (wickRestrict Q) μ (μ.map (wickRestrict Q)) :=
    ⟨(continuous_wickRestrict Q).measurable,rfl⟩
  have hz := (Lp.memLp z).aestronglyMeasurable.aemeasurable
  exact ⟨hz.mk z,hz.measurable_mk,
    (Lp.coeFn_compMeasurePreserving z mp).trans (mp.quasiMeasurePreserving.ae_eq_comp hz.ae_eq_mk)⟩

theorem mem_wickRestrictLp_range_of_measurable_factor (Q : Set ℕ) (μ : Measure (ℕ → ℝ))
    (v : (ℕ → ℝ) →₂[μ] ℝ) (f : (Q → ℝ) → ℝ) (hf : Measurable f)
    (hv : (v : (ℕ → ℝ) → ℝ) =ᵐ[μ] f ∘ wickRestrict Q) :
    v ∈ Set.range (wickRestrictLp Q μ) := by
  let mp : MeasurePreserving (wickRestrict Q) μ (μ.map (wickRestrict Q)) :=
    ⟨(continuous_wickRestrict Q).measurable,rfl⟩
  have hL : MemLp f 2 (μ.map (wickRestrict Q)) :=
    (memLp_map_measure_iff hf.aestronglyMeasurable mp.aemeasurable).mpr
      ((memLp_congr_ae hv).mp (Lp.memLp v))
  refine ⟨hL.toLp f,Lp.ext ?_⟩
  exact (Lp.coeFn_compMeasurePreserving (hL.toLp f) mp).trans
    ((mp.quasiMeasurePreserving.ae_eq_comp hL.coeFn_toLp).trans hv.symm)

/-- If each old selected coordinate can be read measurably from the new
selected coordinates, so can every L² function of the old selected coordinates. -/
theorem coordinateRead_restrictLp_range
    (P Q : Set ℕ) (μ ν : Measure (ℕ → ℝ)) (r : ℕ → ℕ)
    (hr : MeasurePreserving (coordinateRelabel r) ν μ)
    (v : (ℕ → ℝ) →₂[μ] ℝ) (hv : v ∈ Set.range (wickRestrictLp P μ))
    (hR : ∀ k : P, ∃ f : (Q → ℝ) → ℝ, Measurable f ∧
      (fun x : ℕ → ℝ => x (r k.val)) =ᵐ[ν] f ∘ wickRestrict Q) :
    (Lp.compMeasurePreservingₗᵢ ℝ (coordinateRelabel r) hr) v ∈ Set.range (wickRestrictLp Q ν) := by
  obtain ⟨g,hg,hvg⟩ := wickRestrictLp_exists_measurable_factor P μ v hv
  choose f hf hfA using hR
  let F (z : Q → ℝ) (k : P) := f k z
  have hF : Measurable F := measurable_pi_iff.2 hf
  have hA : wickRestrict P ∘ coordinateRelabel r =ᵐ[ν] F ∘ wickRestrict Q := by
    have H := ae_all_iff.2 hfA
    filter_upwards [H] with x hx
    exact funext hx
  apply mem_wickRestrictLp_range_of_measurable_factor Q ν _ (g ∘ F) (hg.comp hF)
  exact (Lp.coeFn_compMeasurePreserving v hr).trans
    ((hr.quasiMeasurePreserving.ae_eq_comp hvg).trans (hA.fun_comp g))

#print axioms coordinateRead_restrictLp_range
end Green17.SymmetricChaos
