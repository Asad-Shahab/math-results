module
public import Green17.TernaryGradeRotation
public import Green17.HilbertUltraPowers
public import Green17.SixOrbitPrefix

public section
open Filter Matrix
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.HilbertUltra

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

noncomputable abbrev ternaryRoleGrade (d : ℕ) (i : ℕ) : Type _ :=
  ↥(symmetricGrade (ι := S i × Fin 2) d)

@[expose] noncomputable def ternaryRotationFamily (d : ℕ) (i : ℕ) :
    ternaryRoleGrade S d i →L[ℝ] ternaryRoleGrade S d i :=
  roleTensorGradeOperator (ternarySiteRotation (S i)) d

theorem ternaryRotationFamily_bound (d i : ℕ) : ‖ternaryRotationFamily S d i‖ ≤ 1 := by
  have hm : ‖ternarySiteRotation (S i)‖ ≤ 1 :=
    roleMatrix_opNorm_le_one _ (ternarySiteRotation_isometry (S := S i))
  exact (roleTensorGradeOperator_bound (ternarySiteRotation (S i)) d).trans
    (by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hm d)

theorem ternaryRotationFamily_pow_bound (d k i : ℕ) : ‖(ternaryRotationFamily S d i)^k‖ ≤ 1 := by
  cases k with
  | zero =>
    rw [pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ k =>
    refine (norm_pow_le' (ternaryRotationFamily S d i) (Nat.succ_pos k)).trans ?_
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg (ternaryRotationFamily S d i)) (ternaryRotationFamily_bound S d i) (k+1)

@[expose] noncomputable def ternaryLimitRotation (U : Ultrafilter ℕ) (d : ℕ) :
    GradeLimit (fun i => S i × Fin 2) U d →L[ℝ] GradeLimit (fun i => S i × Fin 2) U d :=
  limitOperator (ternaryRoleGrade S d) (ternaryRoleGrade S d) U (ternaryRotationFamily S d) 1
    (ternaryRotationFamily_bound S d)

theorem ternaryLimitRotation_pow (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (d k : ℕ) :
    (ternaryLimitRotation S U d)^k =
      limitOperator (ternaryRoleGrade S d) (ternaryRoleGrade S d) U
        (fun i => (ternaryRotationFamily S d i)^k) 1 (ternaryRotationFamily_pow_bound S d k) :=
  limitOperator_pow_of_bound _ U hU _ _ _ (fun _ => 1) (ternaryRotationFamily_pow_bound S d) k

theorem ternaryLimitRotation_six (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (d : ℕ) :
    (ternaryLimitRotation S U d)^6 = 1 := by
  rw [ternaryLimitRotation_pow S U hU]
  exact limitOperator_identity _ U hU _ _ _ (fun i a => by
    change (((roleTensorGradeOperator (ternarySiteRotation (S i)) d)^6) a) = a
    rw [ternaryGradeRotation_six]
    rfl)

theorem ternaryLimitRotation_adjoint (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (d : ℕ) :
    (ternaryLimitRotation S U d).adjoint = (ternaryLimitRotation S U d)^5 := by
  rw [ternaryLimitRotation_pow S U hU]
  exact limitOperator_adjoint_of_pointwise _ U _ _ _ _ _ _ (fun i => ternaryGradeRotation_adjoint (S := S i) d)

theorem ternaryLimitRotation_primitive (U : Ultrafilter ℕ) (d : ℕ)
    (a : GradeFamilies (fun i => S i × Fin 2) d)
    (ha : gradeClass _ U d a ∈ (HilbertUltra.decomposables (lowerGradeGenerators _ U d))ᗮ) :
    ternaryLimitRotation S U d (gradeClass _ U d a) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators _ U d))ᗮ := by
  unfold ternaryLimitRotation
  rw [limitOperator_familyClass]
  exact roleTensorFamilies_primitive _ _ U (fun i => ternarySiteRotation (S i))
    zero_le_one (fun i => roleMatrix_opNorm_le_one _ (ternarySiteRotation_isometry (S := S i)))
    zero_le_one (fun i => roleMatrix_transpose_opNorm_le_one _ (ternarySiteRotation_isometry (S := S i))) a ha

#print axioms ternaryLimitRotation_six
#print axioms ternaryLimitRotation_adjoint
#print axioms ternaryLimitRotation_primitive
end Green17.PhaseHaar
