module
public import Green17.FlatteningContraction

public section
open Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator
namespace Green17.Flattening
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

@[expose] def kroneckerReal (A : Matrix I J ℝ) (B : Matrix K L ℝ) :
    Matrix (I × K) (J × L) ℝ := fun i j => A i.1 j.1 * B i.2 j.2

theorem sum_mulVec_sq_le [DecidableEq J] (A : Matrix I J ℝ) (x : J → ℝ) :
    (∑ i, (A *ᵥ x) i ^ 2) ≤ ‖A‖^2 * ∑ j, x j ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec (toLp 2 x)) 2
  change ‖toLp 2 (A *ᵥ x)‖ ^ 2 ≤ (‖A‖ * ‖toLp 2 x‖)^2 at h
  rw [mul_pow] at h
  simpa only [PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] using h

omit [Fintype I] [Fintype K] in
theorem kroneckerReal_mulVec_components (A : Matrix I J ℝ) (B : Matrix K L ℝ)
    (x : J × L → ℝ) (i : I) (k : K) :
    ((kroneckerReal A B) *ᵥ x) (i,k) =
      (A *ᵥ fun j => (B *ᵥ fun l => x (j,l)) k) i := by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun l _ => by simp only [kroneckerReal]; ring)

theorem sum_kronecker_mulVec_sq_le [DecidableEq J] [DecidableEq L] (A : Matrix I J ℝ) (B : Matrix K L ℝ) (x : J × L → ℝ) :
    (∑ i, ((kroneckerReal A B) *ᵥ x) i ^ 2) ≤ (‖A‖ * ‖B‖)^2 * ∑ j, x j ^ 2 := by
  let z (j : J) (k : K) := (B *ᵥ fun l => x (j,l)) k
  calc
    _ = ∑ k : K, ∑ i : I, (A *ᵥ fun j => z j k) i ^ 2 := by
      rw [Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl
        (fun i _ => congrArg (· ^ 2) (kroneckerReal_mulVec_components A B x i k)))
    _ ≤ ∑ k : K, ‖A‖^2 * ∑ j : J, z j k ^ 2 :=
      Finset.sum_le_sum (fun k _ => sum_mulVec_sq_le A (fun j => z j k))
    _ = ‖A‖^2 * ∑ j : J, ∑ k : K, z j k ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ‖A‖^2 * ∑ j : J, ‖B‖ ^ 2 * ∑ l : L, x (j,l) ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => sum_mulVec_sq_le B (fun l => x (j,l))))
        (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, ← mul_assoc, ← mul_pow, Fintype.sum_prod_type]

theorem opNorm_kroneckerReal_le [DecidableEq J] [DecidableEq L] (A : Matrix I J ℝ) (B : Matrix K L ℝ) :
    ‖kroneckerReal A B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun x => ?_)
  obtain ⟨u,rfl⟩ := (WithLp.equiv 2 (J × L → ℝ)).symm.surjective x
  have h := sum_kronecker_mulVec_sq_le A B u
  have h' : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := I × K) (n := J × L)).trans
      LinearMap.toContinuousLinearMap (kroneckerReal A B) (toLp 2 u)‖ ^ 2 ≤
      (‖A‖ * ‖B‖ * ‖toLp 2 u‖)^2 := by
    change ‖toLp 2 ((kroneckerReal A B) *ᵥ u)‖^2 ≤ (‖A‖ * ‖B‖ * ‖toLp 2 u‖)^2
    rw [mul_pow]
    simpa only [PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] using h
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
    (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) h'

#print axioms opNorm_kroneckerReal_le
end Green17.Flattening
