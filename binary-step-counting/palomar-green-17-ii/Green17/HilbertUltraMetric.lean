module
public import Green17.HilbertUltraAdjoints

/-! The representative map is linear and preserves exact ultralimits of
coordinate distances. -/
public section
open Filter
open scoped Topology
namespace Green17.HilbertUltra

variable {I : Type*} (E : I → Type*)
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

@[expose] noncomputable def familyClassLinear (U : Ultrafilter I) :
    boundedFamilies E →ₗ[ℝ] HilbertLimit E U :=
  UniformSpace.Completion.toComplL.toLinearMap.comp
    ((SeparationQuotient.mkCLM ℝ (PreUltra E U)).toLinearMap.comp (fromFamily E U))

@[simp] theorem familyClassLinear_apply (U : Ultrafilter I) (x : boundedFamilies E) :
    familyClassLinear E U x = familyClass E U x := rfl

theorem tendsto_dist_familyClass (U : Ultrafilter I) (x y : boundedFamilies E) :
    Tendsto (fun i => dist (x.val i) (y.val i)) (U : Filter I)
      (𝓝 (dist (familyClass E U x) (familyClass E U y))) := by
  have h := tendsto_norm_familyClass E U (x-y)
  change Tendsto (fun i => ‖x.val i - y.val i‖) (U : Filter I)
    (𝓝 ‖familyClass E U (x-y)‖) at h
  rw [show familyClass E U (x-y) = familyClass E U x - familyClass E U y from
    (map_sub (familyClassLinear E U) x y)] at h
  simpa only [dist_eq_norm] using h

#print axioms tendsto_dist_familyClass
end Green17.HilbertUltra
