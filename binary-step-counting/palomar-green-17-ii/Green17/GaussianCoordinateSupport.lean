module
public import Green17.GaussianCoordinateL2
public import Green17.AmbientWickSupport

public section
open MeasureTheory Filter
open scoped Topology
namespace Green17.SymmetricChaos

variable (ν : ProbabilityMeasure (ℕ → ℝ)) (K : ℕ → ℕ → ℝ) (hν : HasGaussianCoordinateLaws ν K)

theorem gaussianCoordinateL2_mem_range (Q : Set ℕ) (n : ℕ) (hn : n ∈ Q) :
    gaussianCoordinateL2 ν K hν n ∈ Set.range (wickRestrictLp Q (ν : Measure (ℕ → ℝ))) := by
  let u (x : Q → ℝ) := x ⟨n,hn⟩
  have hm : Measurable u := measurable_pi_apply _
  let q := wickRestrict Q
  have hq : Measurable q := (continuous_wickRestrict Q).measurable
  have hu : MemLp u 2 ((ν : Measure (ℕ → ℝ)).map q) :=
    (memLp_map_measure_iff hm.aestronglyMeasurable hq.aemeasurable).2
      (gaussianCoordinate_memLp ν K hν n)
  refine ⟨hu.toLp u,Lp.ext ?_⟩
  let mp : MeasurePreserving q (ν : Measure (ℕ → ℝ)) ((ν : Measure (ℕ → ℝ)).map q) := ⟨hq,rfl⟩
  exact (Lp.coeFn_compMeasurePreserving (hu.toLp u) mp).trans
    ((mp.quasiMeasurePreserving.ae_eq_comp hu.coeFn_toLp).trans
      (gaussianCoordinateL2_ae ν K hν n).symm)

theorem wickRestrictLp_range_closed (Q : Set ℕ) (μ : Measure (ℕ → ℝ)) :
    IsClosed (Set.range (wickRestrictLp Q μ)) :=
  (wickRestrictLp Q μ).isometry.isClosedEmbedding.isClosed_range

#print axioms gaussianCoordinateL2_mem_range
end Green17.SymmetricChaos
