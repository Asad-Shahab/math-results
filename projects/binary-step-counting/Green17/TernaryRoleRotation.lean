module
public import Green17.TernaryRoleGaussianGram
public import Green17.TernaryRotationAlgebra

public section
open Matrix MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17

@[expose] noncomputable def ternaryRotation : Matrix (Fin 2) (Fin 2) ℝ :=
  rotationMatrix (ternaryScaleA * ternaryScaleB)

theorem ternaryRotation_offDiagonal_sq :
    (ternaryScaleA * ternaryScaleB)^2 = (3:ℝ)/4 := by
  have ha : ternaryScaleA^2 = 3/2 := Real.sq_sqrt (by norm_num)
  have hb : ternaryScaleB^2 = 1/2 := Real.sq_sqrt (by norm_num)
  rw [mul_pow,ha,hb]
  norm_num

theorem ternaryRotation_six : ternaryRotation ^ 6 = 1 :=
  rotationMatrix_six _ ternaryRotation_offDiagonal_sq

theorem ternaryRotation_transpose_eq_pow : ternaryRotationᵀ = ternaryRotation ^ 5 :=
  rotationMatrix_transpose_eq_pow _ ternaryRotation_offDiagonal_sq

theorem ternaryRotation_transpose_mul_self : ternaryRotationᵀ * ternaryRotation = 1 :=
  rotationMatrix_transpose_mul_self _ ternaryRotation_offDiagonal_sq

theorem ternaryNoiseScore_succ_eq_centered (k : Fin 2) (x : Fin 3) :
    ternaryNoiseScore k.succ x = centeredScore2 ternaryScaleA ternaryScaleB k x := by
  fin_cases k <;> fin_cases x <;> norm_num [ternaryNoiseScore,centeredScore2]

/-- Identify the concrete physical score Gram, with orientation and constants,
with the six-power matrix from the finite algebra. -/
theorem ternaryRoleGaussianGram_rotation (j l : Fin 3) :
    (ternaryRoleGaussianMatrix j)ᵀ * ternaryRoleGaussianMatrix l =
      if j = l then 1 else (1/2 : ℝ) •
        (if l = j+1 then ternaryRotation else ternaryRotationᵀ) := by
  classical
  ext k m
  rw [ternaryRoleGaussianGram]
  simp only [ternaryPhaseProbability_atom,ternaryNoiseScore_succ_eq_centered]
  let w : Fin 2 → Fin 3 → ℝ := centeredScore2 ternaryScaleA ternaryScaleB
  change (∑ a : ternaryPhaseSupport, (1/6 : ℝ) *
      (w k (a.val j) * w m (a.val l))) = _
  have he : (∑ a : ternaryPhaseSupport, (1/6 : ℝ) *
      (w k (a.val j) * w m (a.val l))) =
      ∑ a : TernaryAtom, (1/6 : ℝ) * (w k (ternaryRole j a) * w m (ternaryRole l a)) :=
    Fintype.sum_equiv ternaryPhaseSupportEquiv.symm _ _ fun a => by
      have h (i : Fin 3) : ternaryRole i (ternaryPhaseSupportEquiv.symm a) = a.val i :=
        congrArg (fun t : ternaryPhaseSupport => t.val i)
          (ternaryPhaseSupportEquiv.apply_symm_apply a)
      rw [h j,h l]
  rw [he,Fintype.sum_prod_type]
  have hb : (∑ x : Fin 3, ∑ b : Bool, (1/6 : ℝ) *
      (w k (ternaryRole j (x,b)) * w m (ternaryRole l (x,b)))) =
      ∑ x : Fin 3, (1/6 : ℝ) *
        (w k x * w m x + w k (x+j) * w m (x+l)) := by
    apply Finset.sum_congr rfl
    intro x _
    simp only [Fintype.sum_bool,ternaryRole, Bool.false_eq_true,ite_false,ite_true,add_zero,mul_add]
    ring
  rw [hb]
  exact centeredScore2_role_gram ternaryScaleA ternaryScaleB
    (Real.sq_sqrt (by norm_num)) (Real.sq_sqrt (by norm_num)) j l k m

#print axioms ternaryRoleGaussianGram_rotation
end Green17.PhaseHaar
