module
public import Green17.TernaryDiagonalWordMask

public section
open Matrix
open scoped BigOperators MatrixOrder
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J]

@[expose] noncomputable def ternaryRoleColumns (d : ℕ) (r : J → Fin 3)
    (A : Matrix (Fin d → S × Fin 2) J ℝ) :
    Matrix (Fin d → S × ternaryPhaseSupport) J ℝ :=
  fun u j => (wordTensor (ternaryRoleSite S (r j)) d *ᵥ (fun a => A a j)) u

theorem ternaryRoleColumns_mask_eq (d : ℕ) (r : J → Fin 3)
    (A : Matrix (Fin d → S × Fin 2) J ℝ) :
    maskRows (wordMask (fun a : S × ternaryPhaseSupport => ternaryDiagonalRow a.2))
      (ternaryRoleColumns d r A) = (ternaryDiagWord S 0 d)*A := by
  classical
  ext u j
  let p := wordMask (d := d) (fun a : S × ternaryPhaseSupport => ternaryDiagonalRow a.2)
  have h : (ternaryDiagWord S (r j) d) = ternaryDiagWord S 0 d := ternaryDiagWord_same (r j) 0 d
  calc
    _ = ((ternaryDiagWord S (r j) d)*A) u j := by
      unfold ternaryRoleColumns ternaryDiagWord
      by_cases hu : p u
      · simp [Matrix.mul_apply,Matrix.mulVec,dotProduct,maskRows,p,hu]
      · simp [Matrix.mul_apply,maskRows,p,hu]
    _ = _ := by rw [h]

/-- The common Gaussian component comes from diagonal atom rows in all tensor
slots. Removing its exact covariance leaves a positive semidefinite residual. -/
theorem ternaryRoleColumns_common_floor (d : ℕ) (r : J → Fin 3)
    (A : Matrix (Fin d → S × Fin 2) J ℝ) :
    ((ternaryRoleColumns d r A)ᵀ * ternaryRoleColumns d r A -
      ((1/2 : ℝ)^d) • (Aᵀ*A)).PosSemidef := by
  let p := wordMask (d := d) (fun a : S × ternaryPhaseSupport => ternaryDiagonalRow a.2)
  have hm := gram_sub_maskGram_posSemidef p (ternaryRoleColumns d r A)
  rw [ternaryRoleColumns_mask_eq] at hm
  have hg : ((ternaryDiagWord S 0 d)*A)ᵀ * ((ternaryDiagWord S 0 d)*A) =
      ((1/2 : ℝ)^d) • (Aᵀ*A) := by
    rw [Matrix.transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc (ternaryDiagWord S 0 d)ᵀ,
      ternaryDiagWord_gram,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul]
  rwa [hg] at hm

#print axioms ternaryRoleColumns_common_floor
end Green17.PhaseHaar
