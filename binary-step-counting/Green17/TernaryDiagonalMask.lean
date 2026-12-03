module
public import Green17.TernaryRoleSiteLift
public import Green17.MaskedGram

public section
open Matrix MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

@[expose] def ternaryDiagonalRow (a : ternaryPhaseSupport) : Bool :=
  !(ternaryPhaseSupportEquiv.symm a).2

theorem ternaryDiagonal_mask_atom (j : Fin 3) (x : Fin 3) (b : Bool) (k : Fin 2) :
    maskRows ternaryDiagonalRow (ternaryRoleGaussianMatrix j) (ternaryPhaseSupportEquiv (x,b)) k =
      if b then 0 else Real.sqrt (1/6 : ℝ) * ternaryNoiseScore k.succ x := by
  have h : ternaryDiagonalRow (ternaryPhaseSupportEquiv (x,b)) = !b := by
    unfold ternaryDiagonalRow
    rw [Equiv.symm_apply_apply]
  unfold maskRows
  rw [h]
  cases b
  · simp only [Bool.not_false,ite_true,Bool.false_eq_true,ite_false,ternaryRoleGaussianMatrix]
    rw [ternaryPhaseProbability_atom]
    simp [ternaryPhaseSupportEquiv,ternaryRole]
  · simp

theorem ternaryDiagonal_mask_same (j l : Fin 3) :
    maskRows ternaryDiagonalRow (ternaryRoleGaussianMatrix j) =
      maskRows ternaryDiagonalRow (ternaryRoleGaussianMatrix l) := by
  ext a k
  obtain ⟨⟨x,b⟩,rfl⟩ := ternaryPhaseSupportEquiv.surjective a
  rw [ternaryDiagonal_mask_atom,ternaryDiagonal_mask_atom]

theorem ternaryDiagonal_mask_gram (j : Fin 3) :
    (maskRows ternaryDiagonalRow (ternaryRoleGaussianMatrix j))ᵀ *
      maskRows ternaryDiagonalRow (ternaryRoleGaussianMatrix j) =
      (1/2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  classical
  ext k m
  let P := maskRows ternaryDiagonalRow (ternaryRoleGaussianMatrix j)
  change (∑ a : ternaryPhaseSupport, P a k * P a m) = _
  have hp : (∑ a : ternaryPhaseSupport, P a k * P a m) =
      ∑ b : TernaryAtom, P (ternaryPhaseSupportEquiv b) k * P (ternaryPhaseSupportEquiv b) m :=
    Fintype.sum_equiv ternaryPhaseSupportEquiv.symm _ _ (fun a => by rw [Equiv.apply_symm_apply])
  rw [hp,Fintype.sum_prod_type]
  have hs : (Real.sqrt (1/6 : ℝ))^2 = 1/6 := Real.sq_sqrt (by norm_num)
  have he : (∑ x : Fin 3, ∑ b : Bool, P (ternaryPhaseSupportEquiv (x,b)) k *
      P (ternaryPhaseSupportEquiv (x,b)) m) =
        (1/2 : ℝ) * ∑ x, ternaryNoiseWeight x * (ternaryNoiseScore k.succ x * ternaryNoiseScore m.succ x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [P,Fintype.sum_bool,ternaryDiagonal_mask_atom, if_true, Bool.false_eq_true,
      if_false,zero_mul,add_zero,zero_add,ternaryNoiseWeight]
    calc
      _ = (Real.sqrt (1/6 : ℝ))^2 * (ternaryNoiseScore k.succ x * ternaryNoiseScore m.succ x) := by ring
      _ = _ := by rw [hs]; ring
  rw [he,ternaryNoiseScore_orthogonal,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases h : k=m
  · subst m; simp
  · have h' : k.succ ≠ m.succ := fun hh => h (Fin.succ_injective _ hh)
    simp [h,h']

#print axioms ternaryDiagonal_mask_gram
end Green17.PhaseHaar
