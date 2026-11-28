module
public import Green17.JointPrimitiveModel

public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Green17.SymmetricChaos

variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

@[expose] def wickRestrict (S : Set ℕ) (x : ℕ → ℝ) : S → ℝ := fun j => x j.val

theorem continuous_wickRestrict (S : Set ℕ) : Continuous (wickRestrict S) :=
  continuous_pi fun _ => continuous_apply _

@[expose] noncomputable def wickRestrictLp (S : Set ℕ) (ν : Measure (ℕ → ℝ)) :
    ((S → ℝ) →₂[ν.map (wickRestrict S)] ℝ) →ₗᵢ[ℝ] ((ℕ → ℝ) →₂[ν] ℝ) :=
  Lp.compMeasurePreservingₗᵢ ℝ (wickRestrict S) ⟨(continuous_wickRestrict S).measurable,rfl⟩

/-- A Wick expression with all labels in S depends only on those coordinates,
and the L² realization belongs to the closed pullback subspace. -/
theorem ambientWickExpression_mem_restrictLp_range
    (U : Ultrafilter I) (D : ℕ → ℕ) (B : ∀ j, GradeFamilies ιs (D j))
    (ν : Measure (ℕ → ℝ)) (S : Set ℕ) (E : AmbientWickExpression)
    (hE : ∀ j, E.idx j ∈ S)
    (v : (ℕ → ℝ) →₂[ν] ℝ)
    (hv : (v : (ℕ → ℝ) → ℝ) =ᵐ[ν] E.eval ιs U D B) :
    v ∈ Set.range (wickRestrictLp S ν) := by
  let K := primitiveListCovariance ιs U (D ∘ E.idx) (fun j => B (E.idx j))
  let f (x : S → ℝ) := wickLinearEval K (fun j => x ⟨E.idx j,hE j⟩) E.terms
  have hf : Continuous f := continuous_wickLinearEval_comp _ _ (fun _ => continuous_apply _) _
  have hg : AEMeasurable (wickRestrict S) ν := (continuous_wickRestrict S).measurable.aemeasurable
  have hfv : (v : (ℕ → ℝ) → ℝ) =ᵐ[ν] f ∘ wickRestrict S := hv
  have h : MemLp f 2 (ν.map (wickRestrict S)) :=
    (memLp_map_measure_iff hf.aestronglyMeasurable hg).2 ((memLp_congr_ae hfv).1 (Lp.memLp v))
  refine ⟨h.toLp f,Lp.ext ?_⟩
  let mp : MeasurePreserving (wickRestrict S) ν (ν.map (wickRestrict S)) :=
    ⟨(continuous_wickRestrict S).measurable,rfl⟩
  exact (Lp.coeFn_compMeasurePreserving (h.toLp f) mp).trans
    ((mp.quasiMeasurePreserving.ae_eq_comp h.coeFn_toLp).trans hfv.symm)

/-- Taking the L² completion does not introduce dependence on new primitive
coordinates. -/
theorem ambientWickCompletion_mem_restrictLp_range
    (U : Ultrafilter I) (D : ℕ → ℕ) (B : ∀ j, GradeFamilies ιs (D j))
    (ν : Measure (ℕ → ℝ)) (S : Set ℕ) (E : ℕ → AmbientWickExpression)
    (hE : ∀ n j, (E n).idx j ∈ S)
    (v : ℕ → ((ℕ → ℝ) →₂[ν] ℝ)) (V : (ℕ → ℝ) →₂[ν] ℝ)
    (hv : ∀ n, (v n : (ℕ → ℝ) → ℝ) =ᵐ[ν] (E n).eval ιs U D B)
    (hlim : Tendsto v atTop (𝓝 V)) :
    V ∈ Set.range (wickRestrictLp S ν) := by
  have hc := (wickRestrictLp S ν).isometry.isClosedEmbedding.isClosed_range
  exact hc.mem_of_tendsto hlim (.of_forall fun n =>
    ambientWickExpression_mem_restrictLp_range ιs U D B ν S (E n) (hE n) (v n) (hv n))

#print axioms ambientWickCompletion_mem_restrictLp_range
end Green17.SymmetricChaos
