module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Compactness.Compact

/-! The limiting inner product on uniformly bounded families of real
Hilbert vectors, allowing the ambient dimension to vary. -/
public section
open Filter Set
open scoped Topology InnerProductSpace
namespace Green17.HilbertUltra

variable {I : Type*} (E : I → Type*)
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

@[expose] def boundedFamilies : Submodule ℝ ((i : I) → E i) where
  carrier := {x | ∃ R : ℝ, ∀ i, ‖x i‖ ≤ R}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨r,hr⟩ ⟨s,hs⟩
    exact ⟨r+s,fun i => (norm_add_le _ _).trans (add_le_add (hr i) (hs i))⟩
  smul_mem' := by
    rintro c x ⟨r,hr⟩
    refine ⟨‖c‖*r,fun i => ?_⟩
    change ‖c • x i‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hr i) (norm_nonneg _)

theorem exists_bounded_real_ultralimit (U : Ultrafilter I) (f : I → ℝ)
    (h : ∃ R : ℝ, ∀ᶠ i in (U : Filter I), ‖f i‖ ≤ R) :
    ∃ x, Tendsto f (U : Filter I) (𝓝 x) := by
  obtain ⟨R,hR⟩ := h
  have hm : ∀ᶠ i in (U : Filter I), f i ∈ Icc (-R) R :=
    hR.mono (fun i hi => abs_le.mp (by simpa [Real.norm_eq_abs] using hi))
  obtain ⟨x,_,hx⟩ := (isCompact_Icc : IsCompact (Icc (-R) R)).ultrafilter_le_nhds'
    (U.map f) (Ultrafilter.mem_map.mpr hm)
  exact ⟨x,hx⟩

theorem inner_family_bounded (x y : boundedFamilies E) :
    ∃ R : ℝ, ∀ i, ‖(inner ℝ (x.val i) (y.val i))‖ ≤ R := by
  obtain ⟨r,hr⟩ := x.property
  obtain ⟨s,hs⟩ := y.property
  refine ⟨max r 0 * max s 0,fun i => (norm_inner_le_norm _ _).trans ?_⟩
  exact mul_le_mul (le_max_of_le_left (hr i)) (le_max_of_le_left (hs i))
    (norm_nonneg _) (le_max_right _ _)

@[expose] noncomputable def ultraInner (U : Ultrafilter I) (x y : boundedFamilies E) : ℝ :=
  Classical.choose (exists_bounded_real_ultralimit U (fun i => (inner ℝ (x.val i) (y.val i)))
    (let ⟨R,hR⟩ := inner_family_bounded E x y; ⟨R,Eventually.of_forall hR⟩))

theorem tendsto_ultraInner (U : Ultrafilter I) (x y : boundedFamilies E) :
    Tendsto (fun i => (inner ℝ (x.val i) (y.val i))) (U : Filter I) (𝓝 (ultraInner E U x y)) := by
  unfold ultraInner
  exact (exists_bounded_real_ultralimit U (fun i => inner ℝ (x.val i) (y.val i))
    (let ⟨R,hR⟩ := inner_family_bounded E x y; ⟨R,Eventually.of_forall hR⟩)).choose_spec

theorem ultraInner_comm (U : Ultrafilter I) (x y : boundedFamilies E) :
    ultraInner E U x y = ultraInner E U y x := by
  apply tendsto_nhds_unique (tendsto_ultraInner E U x y)
  simpa only [real_inner_comm] using tendsto_ultraInner E U y x

theorem ultraInner_self_nonneg (U : Ultrafilter I) (x : boundedFamilies E) :
    0 ≤ ultraInner E U x x :=
  ge_of_tendsto' (tendsto_ultraInner E U x x) (fun _ => real_inner_self_nonneg)

theorem ultraInner_add_left (U : Ultrafilter I) (x y z : boundedFamilies E) :
    ultraInner E U (x+y) z = ultraInner E U x z + ultraInner E U y z := by
  apply tendsto_nhds_unique (tendsto_ultraInner E U (x+y) z)
  have h := (tendsto_ultraInner E U x z).add (tendsto_ultraInner E U y z)
  convert h using 1
  funext i
  change inner ℝ (x.val i + y.val i) (z.val i) = _
  exact inner_add_left _ _ _

theorem ultraInner_smul_left (U : Ultrafilter I) (c : ℝ) (x y : boundedFamilies E) :
    ultraInner E U (c • x) y = c * ultraInner E U x y := by
  apply tendsto_nhds_unique (tendsto_ultraInner E U (c • x) y)
  have h := (tendsto_const_nhds (x := c)).mul (tendsto_ultraInner E U x y)
  convert h using 1
  funext i
  change inner ℝ (c • x.val i) (y.val i) = _
  exact real_inner_smul_left _ _ _

theorem ultraInner_zero_left (U : Ultrafilter I) (x : boundedFamilies E) :
    ultraInner E U 0 x = 0 := by
  apply tendsto_nhds_unique (tendsto_ultraInner E U 0 x)
  simp

@[expose, instance_reducible] noncomputable def innerCore (U : Ultrafilter I) :
    PreInnerProductSpace.Core ℝ (boundedFamilies E) where
  inner := ultraInner E U
  conj_inner_symm x y := ultraInner_comm E U y x
  re_inner_nonneg x := ultraInner_self_nonneg E U x
  add_left := ultraInner_add_left E U
  smul_left x y c := ultraInner_smul_left E U c x y

#print axioms innerCore
end Green17.HilbertUltra
