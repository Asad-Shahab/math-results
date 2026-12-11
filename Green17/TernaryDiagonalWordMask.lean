module
public import Green17.TernaryDiagonalMask
public import Green17.RoleGradeOperator

public section
open Matrix
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

@[expose] def wordMask {d : ℕ} (p : B → Bool) (u : Fin d → B) : Bool :=
  decide (∀ i, p (u i) = true)

theorem wordTensor_maskRows (M : Matrix B A ℝ) (p : B → Bool) (d : ℕ) :
    wordTensor (maskRows p M) d = maskRows (wordMask p) (wordTensor M d) := by
  classical
  ext u v
  by_cases h : ∀ i, p (u i) = true
  · simp [wordTensor,maskRows,wordMask,h]
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    have hh : ¬ ∀ j, p (u j) = true := fun h => hi (h i)
    simp only [wordTensor,maskRows,wordMask,decide_eq_false hh,Bool.false_eq_true,ite_false]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

variable {S : Type*} [Fintype S] [DecidableEq S]

theorem ternaryRoleSite_mask_diag (j : Fin 3) :
    maskRows (fun a : S × ternaryPhaseSupport => ternaryDiagonalRow a.2) (ternaryRoleSite S j) =
      siteBlockLift (maskRows ternaryDiagonalRow (ternaryRoleGaussianMatrix j)) := by
  ext a b
  by_cases h : a.1=b.1 <;> cases hp : ternaryDiagonalRow a.2 <;>
    simp [maskRows,ternaryRoleSite,siteBlockLift,h,hp]

theorem ternaryRoleSite_mask_same (j l : Fin 3) :
    maskRows (fun a : S × ternaryPhaseSupport => ternaryDiagonalRow a.2) (ternaryRoleSite S j) =
      maskRows (fun a : S × ternaryPhaseSupport => ternaryDiagonalRow a.2) (ternaryRoleSite S l) := by
  rw [ternaryRoleSite_mask_diag,ternaryRoleSite_mask_diag,ternaryDiagonal_mask_same]

theorem ternaryRoleSite_mask_gram (j : Fin 3) :
    let P := maskRows (fun a : S × ternaryPhaseSupport => ternaryDiagonalRow a.2) (ternaryRoleSite S j)
    Pᵀ * P = (1/2 : ℝ) • (1 : Matrix (S × Fin 2) (S × Fin 2) ℝ) := by
  dsimp only
  rw [ternaryRoleSite_mask_diag,siteBlockLift_transpose,← siteBlockLift_mul,
    ternaryDiagonal_mask_gram,siteBlockLift_smul,siteBlockLift_one]

@[expose] noncomputable def ternaryDiagWord (S : Type*) [Fintype S] [DecidableEq S]
    (j : Fin 3) (d : ℕ) :
    Matrix (Fin d → S × ternaryPhaseSupport) (Fin d → S × Fin 2) ℝ :=
  maskRows (wordMask (fun a : S × ternaryPhaseSupport => ternaryDiagonalRow a.2))
    (wordTensor (ternaryRoleSite S j) d)

theorem ternaryDiagWord_same (j l : Fin 3) (d : ℕ) :
    ternaryDiagWord S j d = ternaryDiagWord S l d := by
  unfold ternaryDiagWord
  rw [← wordTensor_maskRows,← wordTensor_maskRows,ternaryRoleSite_mask_same]

theorem ternaryDiagWord_gram (j : Fin 3) (d : ℕ) :
    (ternaryDiagWord S j d)ᵀ * ternaryDiagWord S j d =
      ((1/2 : ℝ)^d) • (1 : Matrix (Fin d → S × Fin 2) (Fin d → S × Fin 2) ℝ) := by
  unfold ternaryDiagWord
  rw [← wordTensor_maskRows,wordTensor_transpose,← wordTensor_mul,
    ternaryRoleSite_mask_gram,wordTensor_smul,wordTensor_one]

#print axioms ternaryDiagWord_gram
end Green17.PhaseHaar
