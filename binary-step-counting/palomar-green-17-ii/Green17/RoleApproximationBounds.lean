module
public import Green17.RolePrimitiveForm
public import Green17.PrimitiveGradedApproximation

public section
open Filter Matrix MeasureTheory WithLp
open scoped Matrix.Norms.L2Operator InnerProductSpace BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct

theorem roleMatrix_opNorm_le_one {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (M : Matrix B A ℝ) (hM : Mᵀ * M = 1) :
    ‖M‖ ≤ 1 := by
  apply Green17.Flattening.opNorm_le_of_sq_bound _ zero_le_one
  intro a
  have h := dotProduct_transpose_mulVec M a (M *ᵥ a)
  rw [Matrix.mulVec_mulVec,hM,Matrix.one_mulVec] at h
  simp only [dotProduct,← pow_two] at h
  simpa only [one_pow,one_mul] using h.symm.le

theorem roleMatrix_transpose_opNorm_le_one {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (M : Matrix B A ℝ) (hM : Mᵀ * M = 1) :
    ‖Mᵀ‖ ≤ 1 := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial M,Matrix.l2_opNorm_conjTranspose]
  exact roleMatrix_opNorm_le_one M hM

theorem roleTensorGrade_crossInner
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (M : Matrix C A ℝ) (N : Matrix C B ℝ) {d : ℕ}
    (a : symmetricGrade (ι := A) d) (b : symmetricGrade (ι := B) d) :
    ⟪roleTensorGrade M a,roleTensorGrade N b⟫_ℝ =
      a.val.ofLp ⬝ᵥ (wordTensor (Mᵀ*N) d *ᵥ b.val.ofLp) := by
  change inner ℝ (toLp 2 (wordTensor M d *ᵥ a.val.ofLp))
    (toLp 2 (wordTensor N d *ᵥ b.val.ofLp)) = _
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]
  exact wordTensor_pairing M N d a.val.ofLp b.val.ofLp

variable (U : Ultrafilter ℕ) (α β : ℕ → Type*)
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

/-- Local finite approximants may be chosen before any embedding. Their
transport is exactly as accurate in the common physical Gaussian space. -/
theorem exists_role_local_primitive_approximation
    (hU : (U : Filter ℕ) ≤ atTop)
    (M : ∀ i, Matrix (β i) (α i) ℝ) (hiso : ∀ i, (M i)ᵀ*M i = 1)
    (X : ∀ i, (α i → ℝ) →₂[std (α i)] ℝ)
    (hX : UniformlyGraded α X) (R : ℝ) (hR : ∀ i, ‖X i‖ ≤ R)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F : PrimitiveFiniteForm U α, ∀ᶠ i in (U : Filter ℕ),
      dist ((F.roleMap U α β M zero_le_one (fun n => roleMatrix_opNorm_le_one (M n) (hiso n))
        zero_le_one (fun n => roleMatrix_transpose_opNorm_le_one (M n) (hiso n))).physical U β i)
        (roleGaussianPullback (M i) (hiso i) (X i)) ≤ ε := by
  obtain ⟨F,hF⟩ := primitiveApproximable_of_uniformlyGraded U α hU X hX R hR ε hε
  refine ⟨F,?_⟩
  filter_upwards [hF] with i hi
  rw [PrimitiveFiniteForm.roleMap_physical U α β F M _ _ _ _ hiso]
  exact ((roleGaussianPullback (M i) (hiso i)).isometry.dist_eq _ _).le.trans hi

#print axioms exists_role_local_primitive_approximation
end Green17.SymmetricChaos
