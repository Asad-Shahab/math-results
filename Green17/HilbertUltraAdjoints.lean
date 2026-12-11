module
public import Green17.HilbertUltraOperators

/-! Coordinatewise adjoint identities hold on the completed limits, including
vectors not represented by a particular bounded family. -/
public section
open Set Filter
open scoped InnerProductSpace Topology
namespace Green17.HilbertUltra

variable {I : Type*} (E F : I → Type*)
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]

theorem denseRange_familyClass (U : Ultrafilter I) : DenseRange (familyClass E U) := by
  apply Dense.mono _ UniformSpace.Completion.denseRange_coe
  rintro _ ⟨q,rfl⟩
  obtain ⟨x,rfl⟩ := SeparationQuotient.surjective_mk q
  refine ⟨(show boundedFamilies E from x),?_⟩
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem limitOperator_adjoint_pair (U : Ultrafilter I)
    (T : ∀ i, E i →L[ℝ] F i) (S : ∀ i, F i →L[ℝ] E i)
    (C C' : ℝ) (hC : ∀ i, ‖T i‖ ≤ C) (hC' : ∀ i, ‖S i‖ ≤ C')
    (h : ∀ i x y, ⟪T i x,y⟫_ℝ = ⟪x,S i y⟫_ℝ)
    (x : HilbertLimit E U) (y : HilbertLimit F U) :
    ⟪limitOperator E F U T C hC x,y⟫_ℝ =
      ⟪x,limitOperator F E U S C' hC' y⟫_ℝ := by
  let A := limitOperator E F U T C hC
  let B := limitOperator F E U S C' hC'
  change ⟪A x,y⟫_ℝ = ⟪x,B y⟫_ℝ
  refine isClosed_property (e := Prod.map (familyClass E U) (familyClass F U))
    ((denseRange_familyClass E U).prodMap (denseRange_familyClass F U))
    (p := fun q => ⟪A q.1,q.2⟫_ℝ = ⟪q.1,B q.2⟫_ℝ)
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ (x,y)
  rintro ⟨a,b⟩
  change ⟪A (familyClass E U a),familyClass F U b⟫_ℝ =
    ⟪familyClass E U a,B (familyClass F U b)⟫_ℝ
  have h₁ := tendsto_inner_limitOperator E F U T C hC a b
  have h₂ := tendsto_inner_limitOperator F E U S C' hC' b a
  have hseq : (fun i => ⟪T i (a.val i),b.val i⟫_ℝ) =
      (fun i => ⟪S i (b.val i),a.val i⟫_ℝ) := by
    funext i
    rw [h,real_inner_comm]
  rw [hseq] at h₁
  exact (tendsto_nhds_unique h₁ h₂).trans ((real_inner_comm (familyClass E U a) (B (familyClass F U b))))

#print axioms limitOperator_adjoint_pair
end Green17.HilbertUltra
