module
public import Green17.TernaryRoleSiteLift
public import Green17.RoleGradeOperator

public section
open Matrix
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {S : Type*} [Fintype S] [DecidableEq S]

@[expose] noncomputable def ternarySiteRotation (S : Type*) [DecidableEq S] :
    Matrix (S × Fin 2) (S × Fin 2) ℝ := siteBlockLift ternaryRotation

theorem ternarySiteRotation_six : (ternarySiteRotation S)^6 = 1 := by
  unfold ternarySiteRotation
  rw [← siteBlockLift_pow, ternaryRotation_six, siteBlockLift_one]

theorem ternarySiteRotation_transpose_pow :
    (ternarySiteRotation S)ᵀ = (ternarySiteRotation S)^5 := by
  unfold ternarySiteRotation
  rw [siteBlockLift_transpose, ternaryRotation_transpose_eq_pow, siteBlockLift_pow]

theorem ternaryGradeRotation_six (d : ℕ) :
    (roleTensorGradeOperator (ternarySiteRotation S) d)^6 = 1 := by
  rw [← roleTensorGradeOperator_pow, ternarySiteRotation_six, roleTensorGradeOperator_one]

theorem ternarySiteRotation_isometry :
    (ternarySiteRotation S)ᵀ * ternarySiteRotation S = 1 := by
  unfold ternarySiteRotation
  rw [siteBlockLift_transpose,← siteBlockLift_mul,ternaryRotation_transpose_mul_self,siteBlockLift_one]

theorem ternaryGradeRotation_adjoint (d : ℕ) :
    (roleTensorGradeOperator (ternarySiteRotation S) d).adjoint =
      (roleTensorGradeOperator (ternarySiteRotation S) d)^5 := by
  rw [roleTensorGradeOperator_adjoint,ternarySiteRotation_transpose_pow,roleTensorGradeOperator_pow]

theorem ternaryRoleSite_wordGram (j l : Fin 3) (d : ℕ) :
    wordTensor ((ternaryRoleSite S j)ᵀ * ternaryRoleSite S l) d =
      if j=l then 1 else ((1/2 : ℝ)^d) •
        (if l=j+1 then wordTensor (ternarySiteRotation S) d
          else (wordTensor (ternarySiteRotation S) d)ᵀ) := by
  rw [ternaryRoleSite_gram]
  by_cases h : j=l
  · simp [h,wordTensor_one]
  by_cases g : l=j+1
  · simp [h,g,wordTensor_smul,ternarySiteRotation]
  · simp [h,g,wordTensor_smul,ternarySiteRotation]

#print axioms ternaryRoleSite_wordGram
end Green17.PhaseHaar
