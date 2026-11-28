module
public import Green17.HilbertUltralimitForm
public import Mathlib.Analysis.InnerProductSpace.Completion

/-! Completed real Hilbert ultraproduct: zero-ultranorm sequences are
identified, then Mathlib supplies the Hilbert completion. -/
public section
open Filter Set
open scoped Topology InnerProductSpace
namespace Green17.HilbertUltra

variable {I : Type*} (E : I → Type*)
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- Uniformly bounded families with the seminorm induced by the ultralimit. -/
@[expose] def PreUltra (_U : Ultrafilter I) : Type _ := ↥(boundedFamilies E)

instance (U : Ultrafilter I) : AddCommGroup (PreUltra E U) :=
  inferInstanceAs (AddCommGroup (boundedFamilies E))

instance (U : Ultrafilter I) : Module ℝ (PreUltra E U) :=
  inferInstanceAs (Module ℝ (boundedFamilies E))

@[expose, instance_reducible] noncomputable def preCore (U : Ultrafilter I) :
    PreInnerProductSpace.Core ℝ (PreUltra E U) :=
  innerCore E U

noncomputable instance (U : Ultrafilter I) : SeminormedAddCommGroup (PreUltra E U) :=
  letI : PreInnerProductSpace.Core ℝ (PreUltra E U) := preCore E U
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)

noncomputable instance (U : Ultrafilter I) : InnerProductSpace ℝ (PreUltra E U) :=
  InnerProductSpace.ofCore (preCore E U)

@[expose] noncomputable def fromFamily (U : Ultrafilter I) : boundedFamilies E →ₗ[ℝ] PreUltra E U :=
  LinearMap.id

@[simp] theorem inner_fromFamily (U : Ultrafilter I) (x y : boundedFamilies E) :
    ⟪fromFamily E U x,fromFamily E U y⟫_ℝ = ultraInner E U x y := rfl

/-- The true Hilbert space after separated quotient and completion. -/
abbrev HilbertLimit (U : Ultrafilter I) :=
  UniformSpace.Completion (SeparationQuotient (PreUltra E U))

@[expose] noncomputable def familyClass (U : Ultrafilter I) (x : boundedFamilies E) :
    HilbertLimit E U :=
  let z : SeparationQuotient (PreUltra E U) := SeparationQuotient.mk (fromFamily E U x)
  z

theorem inner_familyClass (U : Ultrafilter I) (x y : boundedFamilies E) :
    ⟪familyClass E U x,familyClass E U y⟫_ℝ = ultraInner E U x y := by
  rw [familyClass,familyClass,UniformSpace.Completion.inner_coe,
    SeparationQuotient.inner_mk_mk,inner_fromFamily]

theorem tendsto_inner_familyClass (U : Ultrafilter I) (x y : boundedFamilies E) :
    Tendsto (fun i => ⟪x.val i,y.val i⟫_ℝ) (U : Filter I)
      (𝓝 ⟪familyClass E U x,familyClass E U y⟫_ℝ) := by
  rw [inner_familyClass]
  exact tendsto_ultraInner E U x y

set_option backward.isDefEq.respectTransparency false in
theorem tendsto_norm_familyClass (U : Ultrafilter I) (x : boundedFamilies E) :
    Tendsto (fun i => ‖x.val i‖) (U : Filter I) (𝓝 ‖familyClass E U x‖) := by
  have h := (Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_inner_familyClass E U x x))
  have he : Real.sqrt (inner ℝ (familyClass E U x) (familyClass E U x)) =
      ‖familyClass E U x‖ := (norm_eq_sqrt_real_inner (familyClass E U x)).symm
  simpa only [Function.comp_def,he,real_inner_self_eq_norm_sq,Real.sqrt_sq_eq_abs,abs_norm] using h

theorem familyClass_eq_zero_iff (U : Ultrafilter I) (x : boundedFamilies E) :
    familyClass E U x = 0 ↔ Tendsto (fun i => ‖x.val i‖) (U : Filter I) (𝓝 0) := by
  constructor
  · intro h
    simpa [h] using tendsto_norm_familyClass E U x
  · intro h
    exact norm_eq_zero.mp (tendsto_nhds_unique (tendsto_norm_familyClass E U x) h)

#print axioms inner_familyClass
#print axioms familyClass_eq_zero_iff
end Green17.HilbertUltra
