module
public import Green17.RoleTensorSymmetrize
public import Green17.ConcatGradeLimit

public section
open Matrix WithLp Filter
open scoped Topology BigOperators InnerProductSpace Matrix.Norms.L2Operator
namespace Green17.SymmetricChaos

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem roleTensorGrade_adjoint (M : Matrix B A ℝ) {d : ℕ}
    (a : symmetricGrade (ι := A) d) (b : symmetricGrade (ι := B) d) :
    ⟪b, roleTensorGrade M a⟫_ℝ = ⟪roleTensorGrade Mᵀ b,a⟫_ℝ := by
  change inner ℝ b.val (toLp 2 (wordTensor M d *ᵥ a.val.ofLp)) =
    inner ℝ (toLp 2 (wordTensor Mᵀ d *ᵥ b.val.ofLp)) a.val
  simp only [PiLp.inner_apply,Real.inner_apply]
  change b.val.ofLp ⬝ᵥ (wordTensor M d *ᵥ a.val.ofLp) =
    (wordTensor Mᵀ d *ᵥ b.val.ofLp) ⬝ᵥ a.val.ofLp
  rw [← wordTensor_transpose, dotProduct_comm ((wordTensor M d)ᵀ *ᵥ b.val.ofLp)]
  exact (dotProduct_transpose_mulVec (wordTensor M d) a.val.ofLp b.val.ofLp).symm

theorem norm_roleTensorGrade_le (M : Matrix B A ℝ) {d : ℕ} (a : symmetricGrade (ι := A) d) :
    ‖roleTensorGrade M a‖ ≤ ‖M‖^d * ‖a‖ := by
  change ‖toLp 2 (wordTensor M d *ᵥ a.val.ofLp)‖ ≤ ‖M‖^d * ‖a.val‖
  rw [← wordNorm_eq_toLp_norm]
  refine (wordNorm_wordTensor_mulVec_le M d _).trans_eq ?_
  rw [wordNorm_eq_toLp_norm]

variable {I : Type*} (α β : I → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
  [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

@[expose] noncomputable def roleTensorFamilies (M : ∀ i, Matrix (β i) (α i) ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hM : ∀ i, ‖M i‖ ≤ C) {d : ℕ} (a : GradeFamilies α d) : GradeFamilies β d :=
  ⟨fun i => roleTensorGrade (M i) (a.val i),by
    obtain ⟨R,hR⟩ := a.property
    refine ⟨C^d * max R 0,fun i => (norm_roleTensorGrade_le _ _).trans ?_⟩
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hM i) d)
      ((hR i).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)⟩

theorem roleTensorFamilies_concat (M : ∀ i, Matrix (β i) (α i) ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hM : ∀ i, ‖M i‖ ≤ C) {p q : ℕ}
    (a : GradeFamilies α p) (b : GradeFamilies α q) :
    roleTensorFamilies α β M hC hM (concatFamilies α a b) =
      concatFamilies β (roleTensorFamilies α β M hC hM a) (roleTensorFamilies α β M hC hM b) := by
  apply Subtype.ext
  exact funext fun i => roleTensorGrade_concat (M i) (a.val i) (b.val i)

/-- A bounded role tensor map preserves primitives because its adjoint carries
every target decomposable generator to a source decomposable generator. -/
theorem roleTensorFamilies_primitive (U : Ultrafilter I)
    (M : ∀ i, Matrix (β i) (α i) ℝ) {C D : ℝ}
    (hC : 0 ≤ C) (hM : ∀ i, ‖M i‖ ≤ C) (hD : 0 ≤ D) (hMT : ∀ i, ‖(M i)ᵀ‖ ≤ D)
    {d : ℕ} (a : GradeFamilies α d)
    (ha : gradeClass α U d a ∈ (HilbertUltra.decomposables (lowerGradeGenerators α U d))ᗮ) :
    gradeClass β U d (roleTensorFamilies α β M hC hM a) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators β U d))ᗮ := by
  rw [HilbertUltra.decomposables,Submodule.orthogonal_closure,Submodule.mem_orthogonal]
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p,q,he,hp,hq,b,c,rfl⟩ := hz
    subst d
    let T := fun i => (M i)ᵀ
    let X := roleTensorFamilies α β M hC hM a
    let Y := concatFamilies β b c
    let Y' := roleTensorFamilies β α T hD hMT Y
    have hy : gradeClass α U (p+q) Y' ∈ lowerGradeGenerators α U (p+q) := by
      unfold Y' Y
      rw [roleTensorFamilies_concat]
      exact ⟨p,q,rfl,hp,hq,_,_,rfl⟩
    have h0 := HilbertUltra.primitive_inner_generator_zero _ ha hy
    have h1 := HilbertUltra.tendsto_inner_familyClass _ U Y X
    have h2 := HilbertUltra.tendsto_inner_familyClass _ U Y' a
    have heq (i : I) : ⟪Y.val i,X.val i⟫_ℝ = ⟪Y'.val i,a.val i⟫_ℝ :=
      roleTensorGrade_adjoint (M i) (a.val i) (Y.val i)
    simp_rw [heq] at h1
    exact (tendsto_nhds_unique h1 h2).trans h0
  | zero => exact inner_zero_left _
  | add x y _ _ hx hy => rw [inner_add_left,hx,hy,add_zero]
  | smul c x _ hx => rw [real_inner_smul_left,hx,mul_zero]

#print axioms roleTensorFamilies_primitive
end Green17.SymmetricChaos
