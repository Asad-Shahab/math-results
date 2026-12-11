module
public import Green17.TernaryPhaseSupportLaw
public import Green17.RoleTensorFlatten

public section
open Matrix MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17

/-- Coefficients for the two centered modes of one role, expressed in the
shared independent Gaussian coordinates indexed by the six ternary atoms. -/
@[expose] noncomputable def ternaryRoleGaussianMatrix (j : Fin 3) :
    Matrix ternaryPhaseSupport (Fin 2) ℝ :=
  fun a k => Real.sqrt ((ternaryPhaseProbability : Measure ternaryPhaseSupport).real {a}) *
    ternaryNoiseScore k.succ (a.val j)

theorem ternaryPhase_role_sum (j : Fin 3) (g : Fin 3 → ℝ) :
    (∑ a : ternaryPhaseSupport,
      (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {a} * g (a.val j)) =
      ∑ b, ternaryNoiseWeight b * g b := by
  classical
  let u := fun a : ternaryPhaseSupport =>
    (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {a}
  change (∑ a, u a * g (a.val j)) = _
  calc
    _ = ∑ a : ternaryPhaseSupport, ∑ b : Fin 3, (if a.val j = b then u a else 0) * g b := by
      apply Finset.sum_congr rfl
      intro a _
      simp [ite_mul]
    _ = ∑ b : Fin 3, (∑ a : ternaryPhaseSupport, if a.val j = b then u a else 0) * g b := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by simp_rw [u, ternaryPhaseProbability_uniform_role]

/-- The Gram matrix between two Gaussian role maps is precisely the discrete
cross-role second-moment matrix. -/
theorem ternaryRoleGaussianGram (j l : Fin 3) (k m : Fin 2) :
    ((ternaryRoleGaussianMatrix j)ᵀ * ternaryRoleGaussianMatrix l) k m =
      ∑ a : ternaryPhaseSupport,
        (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {a} *
          (ternaryNoiseScore k.succ (a.val j) * ternaryNoiseScore m.succ (a.val l)) := by
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.transpose_apply]
  unfold ternaryRoleGaussianMatrix
  let v := (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {a}
  have hv : 0 ≤ v := measureReal_nonneg
  have h : (Real.sqrt v)^2 = v := Real.sq_sqrt hv
  change (Real.sqrt v * _) * (Real.sqrt v * _) = v * _
  calc
    _ = (Real.sqrt v)^2 *
        (ternaryNoiseScore k.succ (a.val j) * ternaryNoiseScore m.succ (a.val l)) := by ring
    _ = _ := by rw [h]

theorem ternaryRoleGaussian_isometry (j : Fin 3) :
    (ternaryRoleGaussianMatrix j)ᵀ * ternaryRoleGaussianMatrix j = 1 := by
  classical
  ext k m
  rw [ternaryRoleGaussianGram, ternaryPhase_role_sum j
    (fun x => ternaryNoiseScore k.succ x * ternaryNoiseScore m.succ x),
    ternaryNoiseScore_orthogonal, Matrix.one_apply]
  by_cases hm : k=m
  · subst m
    simp
  · have hs : k.succ ≠ m.succ := fun h => hm (Fin.succ_injective _ h)
    simp [hm, hs]

theorem ternaryRoleGaussian_discrete_mean (j : Fin 3) (k : Fin 2) :
    ∑ a : ternaryPhaseSupport,
      (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {a} *
        ternaryNoiseScore k.succ (a.val j) = 0 := by
  rw [ternaryPhase_role_sum]
  have h := ternaryNoiseScore_orthogonal k.succ 0
  have h0 (a : Fin 3) : ternaryNoiseScore 0 a = 1 := by simp [ternaryNoiseScore]
  simpa only [h0, mul_one, ite_eq_right (Fin.succ_ne_zero k)] using h

#print axioms ternaryRoleGaussianGram
#print axioms ternaryRoleGaussian_isometry
end Green17.PhaseHaar
