module
public import Green17.PrimitiveMonomialMoments
public import Mathlib.Analysis.Matrix.Order

public section
open MeasureTheory Filter WithLp Matrix
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct

theorem covarianceEval_eq_integral {ι : Type*} [Fintype ι] [DecidableEq ι] {d e : ℕ}
    (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ) (hA : Symmetric A) (hB : Symmetric B) :
    (∫ x, chaos A x * chaos B x ∂std ι) =
      if h : e=d then (d.factorial : ℝ) * ∑ w, A w * (transportArray h B) w else 0 := by
  by_cases h : e=d
  · subst e
    rw [dite_eq_left rfl]
    exact integral_chaos_mul_symmetric hA hB
  · rw [dite_eq_right h]
    exact integral_chaos_mul_different_degrees (Ne.symm h) A B

variable {I J : Type*} (ιs : I → Type*)
variable [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

theorem primitive_covariance_integral_tendsto (U : Ultrafilter I) (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (a b : J) :
    Tendsto (fun i => ∫ x, chaos ((B a).val i).val.ofLp x * chaos ((B b).val i).val.ofLp x ∂std (ιs i))
      (U : Filter I) (𝓝 (primitiveListCovariance ιs U D B a b)) := by
  unfold primitiveListCovariance
  by_cases h : D b = D a
  · rw [dite_eq_left h]
    have he (i : I) : (∫ x, chaos ((B a).val i).val.ofLp x * chaos ((B b).val i).val.ofLp x
        ∂std (ιs i)) = primitiveCovarianceEval ιs h (B a) (B b) i := by
      rw [covarianceEval_eq_integral _ _ ((B a).val i).property ((B b).val i).property, dite_eq_left h]
      rfl
    simpa only [he] using primitiveCovarianceEval_tendsto ιs U h (B a) (B b)
  · rw [dite_eq_right h]
    have he (i : I) : (∫ x, chaos ((B a).val i).val.ofLp x * chaos ((B b).val i).val.ofLp x
        ∂std (ιs i)) = 0 :=
      integral_chaos_mul_different_degrees (Ne.symm h) _ _
    simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : I => (0:ℝ)) (U : Filter I) (𝓝 0))

theorem primitive_covariance_symmetric (U : Ultrafilter I) (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (a b : J) :
    primitiveListCovariance ιs U D B a b = primitiveListCovariance ιs U D B b a := by
  have h := primitive_covariance_integral_tendsto ιs U D B a b
  have h' := primitive_covariance_integral_tendsto ιs U D B b a
  have he : (fun i => ∫ x, chaos ((B a).val i).val.ofLp x * chaos ((B b).val i).val.ofLp x ∂std (ιs i)) =
      fun i => ∫ x, chaos ((B b).val i).val.ofLp x * chaos ((B a).val i).val.ofLp x ∂std (ιs i) := by
    funext i
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun _ => mul_comm _ _
  rw [he] at h
  exact tendsto_nhds_unique h h'

/-- The limiting matrix is positive semidefinite, including singular and
heterogeneous-degree cases. -/
theorem primitive_covariance_posSemidef [Fintype J] [DecidableEq J]
    (U : Ultrafilter I) (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j))) :
    (Matrix.of (primitiveListCovariance ιs U D B)).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext a b
    exact primitive_covariance_symmetric ιs U D B b a
  · intro v
    let K := primitiveListCovariance ιs U D B
    let f (i : I) (a : J) (x : ιs i → ℝ) := chaos ((B a).val i).val.ofLp x
    let F (i : I) := ∑ a, ∑ b, (v a * v b) * ∫ x, f i a x * f i b x ∂std (ιs i)
    have hF : Tendsto F (U : Filter I) (𝓝 (∑ a, ∑ b, (v a * v b) * K a b)) := by
      refine tendsto_finsetSum _ (fun a _ => tendsto_finsetSum _ (fun b _ => ?_))
      exact (primitive_covariance_integral_tendsto ιs U D B a b).const_mul _
    have hnon (i : I) : 0 ≤ F i := by
      have hi (a b : J) : Integrable (fun x => f i a x * f i b x) (std (ιs i)) :=
        (memLp_chaos ((B a).val i).val.ofLp).integrable_mul (memLp_chaos ((B b).val i).val.ofLp)
      have he : F i = ∫ x, (∑ a, v a * f i a x)^2 ∂std (ιs i) := by
        unfold F
        simp_rw [← integral_const_mul]
        calc
          _ = ∑ a, ∫ x, ∑ b, (v a*v b) * (f i a x*f i b x) ∂std (ιs i) := by
            apply Finset.sum_congr rfl
            intro a _
            exact (integral_finsetSum Finset.univ (fun b _ => (hi a b).const_mul (v a*v b))).symm
          _ = ∫ x, ∑ a, ∑ b, (v a*v b) * (f i a x*f i b x) ∂std (ιs i) :=
            (integral_finsetSum Finset.univ (fun a _ => integrable_finsetSum _ (fun b _ =>
              (hi a b).const_mul (v a*v b)))).symm
          _ = _ := by
            apply integral_congr_ae
            filter_upwards with x
            simp only [pow_two, Finset.sum_mul_sum]
            apply Finset.sum_congr rfl
            intro a _
            apply Finset.sum_congr rfl
            intro b _
            ring
      rw [he]
      exact integral_nonneg (fun x => sq_nonneg _)
    have h := ge_of_tendsto hF (Filter.Eventually.of_forall hnon)
    convert h using 1
    simp only [star_trivial, Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    change v a * (K a b * v b) = (v a * v b) * K a b
    ring

#print axioms primitive_covariance_posSemidef
end Green17.SymmetricChaos
