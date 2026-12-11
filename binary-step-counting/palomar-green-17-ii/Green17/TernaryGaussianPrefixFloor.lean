module
public import Green17.TernaryMixedGradeCommonFloor
public import Green17.GaussianPrefix

public section
open Matrix Filter
open scoped MatrixOrder
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- On the normalized shared prefix, the full three-role covariance dominates
the common-copy covariance used by the Gaussian positivity theorem. -/
theorem ternaryGaussianPrefix_commonCov_sub_posSemidef
    (U : Ultrafilter ℕ) (D : ℕ) (g : J → Fin (D+1))
    (a : ∀ j, GradeFamilies (fun i => S i × Fin 2) (g j).val)
    (hA : ∀ j k, primitivePairCovariance _ U (a j) (a k) = if j=k then 1 else 0) :
    (Matrix.of (fun j k : Fin 3 × J => primitivePairCovariance _ U
      (ternaryRoleImage S j.1 (a j.2)) (ternaryRoleImage S k.1 (a k.2))) -
      Green17.GaussianPrefix.commonCov ((1/2 : ℝ)^D)).PosSemidef := by
  have h := ternaryMixedGradeCovariance_common_floor S U D
    (fun j : Fin 3 × J => g j.2) Prod.fst (fun j => a j.2)
  have he :
      ((1/2 : ℝ)^D) • (Matrix.of (fun j k : Fin 3 × J => primitivePairCovariance _ U (a j.2) (a k.2))) =
        Green17.GaussianPrefix.commonCov ((1/2 : ℝ)^D) := by
    ext j k
    rw [Green17.GaussianPrefix.commonCov_apply,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,hA]
  rw [he] at h
  exact h

#print axioms ternaryGaussianPrefix_commonCov_sub_posSemidef
end Green17.PhaseHaar
