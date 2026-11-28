module
public import Green17.RoleApproximationBounds

public section
open Filter Matrix WithLp
open scoped Matrix.Norms.L2Operator BigOperators InnerProductSpace
namespace Green17.SymmetricChaos

variable {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

theorem wordTensor_smul (c : ℝ) (M : Matrix B A ℝ) (d : ℕ) :
    wordTensor (c • M) d = (c^d) • wordTensor M d := by
  ext a b
  simp [wordTensor, Finset.prod_mul_distrib]

theorem roleTensorGrade_identity {d : ℕ} (a : symmetricGrade (ι := A) d) :
    roleTensorGrade (1 : Matrix A A ℝ) a = a := by
  apply Subtype.ext
  change toLp 2 (wordTensor (1 : Matrix A A ℝ) d *ᵥ a.val.ofLp) = a.val
  rw [wordTensor_one, Matrix.one_mulVec, toLp_ofLp]

theorem roleTensorGrade_mul (M : Matrix C B ℝ) (N : Matrix B A ℝ) {d : ℕ}
    (a : symmetricGrade (ι := A) d) :
    roleTensorGrade (M*N) a = roleTensorGrade M (roleTensorGrade N a) := by
  apply Subtype.ext
  change toLp 2 (wordTensor (M*N) d *ᵥ a.val.ofLp) =
    toLp 2 (wordTensor M d *ᵥ (wordTensor N d *ᵥ a.val.ofLp))
  rw [wordTensor_mul, mulVec_mulVec]

@[expose] noncomputable def roleTensorGradeLinear (M : Matrix B A ℝ) (d : ℕ) :
    symmetricGrade (ι := A) d →ₗ[ℝ] symmetricGrade (ι := B) d where
  toFun := roleTensorGrade M
  map_add' a b := by
    apply Subtype.ext
    change toLp 2 (wordTensor M d *ᵥ (a.val.ofLp + b.val.ofLp)) =
      toLp 2 (wordTensor M d *ᵥ a.val.ofLp + wordTensor M d *ᵥ b.val.ofLp)
    rw [Matrix.mulVec_add]
  map_smul' c a := by
    apply Subtype.ext
    change toLp 2 (wordTensor M d *ᵥ (c • a.val.ofLp)) =
      toLp 2 (c • (wordTensor M d *ᵥ a.val.ofLp))
    rw [Matrix.mulVec_smul]

@[expose] noncomputable def roleTensorGradeOperator (M : Matrix B A ℝ) (d : ℕ) :
    symmetricGrade (ι := A) d →L[ℝ] symmetricGrade (ι := B) d :=
  (roleTensorGradeLinear M d).mkContinuous (‖M‖^d) (norm_roleTensorGrade_le M)

theorem roleTensorGradeOperator_bound (M : Matrix B A ℝ) (d : ℕ) :
    ‖roleTensorGradeOperator M d‖ ≤ ‖M‖^d :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_roleTensorGrade_le M)

theorem roleTensorGradeOperator_mul (M : Matrix C B ℝ) (N : Matrix B A ℝ) (d : ℕ) :
    roleTensorGradeOperator (M*N) d =
      (roleTensorGradeOperator M d).comp (roleTensorGradeOperator N d) :=
  ContinuousLinearMap.ext (roleTensorGrade_mul M N)

theorem roleTensorGradeOperator_one (d : ℕ) :
    roleTensorGradeOperator (1 : Matrix A A ℝ) d = 1 :=
  ContinuousLinearMap.ext roleTensorGrade_identity

theorem roleTensorGradeOperator_pow (M : Matrix A A ℝ) (d k : ℕ) :
    roleTensorGradeOperator (M^k) d = (roleTensorGradeOperator M d)^k := by
  induction k with
  | zero => simpa only [pow_zero] using (roleTensorGradeOperator_one (A := A) d)
  | succ k ih =>
    rw [pow_succ,roleTensorGradeOperator_mul,ih,pow_succ]
    rfl

theorem roleTensorGradeOperator_adjoint (M : Matrix B A ℝ) (d : ℕ) :
    (roleTensorGradeOperator M d).adjoint = roleTensorGradeOperator Mᵀ d := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro y x
  exact (roleTensorGrade_adjoint M x y).symm

#print axioms roleTensorGradeOperator_pow
end Green17.SymmetricChaos
