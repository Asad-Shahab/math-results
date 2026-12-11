module
public import Green17.OrderedWickLimit
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

public section
open MeasureTheory Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator RealInnerProductSpace
namespace Green17.Flattening

theorem opNorm_le_hsNorm {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) : ‖A‖ ≤ hsNorm A := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (hsNorm_nonneg A) (fun x => ?_)
  obtain ⟨u,rfl⟩ := (WithLp.equiv 2 (J → ℝ)).symm.surjective x
  change ‖toLp 2 (A *ᵥ u)‖ ≤ hsNorm A * ‖toLp 2 u‖
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
    (mul_nonneg (hsNorm_nonneg _) (norm_nonneg _))
  rw [mul_pow, hsNorm_sq]
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ =>
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) u)

#print axioms opNorm_le_hsNorm
end Green17.Flattening

namespace Green17.SymmetricChaos
open HermiteProduct Green17.Flattening
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem wordNorm_le_norm_chaosL2 {d : ℕ} {A : (Fin d → ι) → ℝ} (hA : Symmetric A) :
    wordNorm A ≤ ‖chaosL2 A‖ := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (norm_nonneg _)
  rw [norm_chaosL2_sq, integral_chaos_mul_symmetric hA hA, wordNorm_sq]
  simp_rw [← pow_two]
  have h : (1 : ℝ) ≤ (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  exact le_mul_of_one_le_left (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) h

@[expose] noncomputable def multiplicationConstant (d e : ℕ) : ℝ :=
  ∑ r : Fin (min d e+1), ‖slotFactor (d-r.val) (e-r.val) r.val‖ *
    Real.sqrt ((((d-r.val)+(e-r.val)).factorial : ℕ) : ℝ)

theorem norm_productTermL2_le {d e : ℕ} (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ)
    (r : Fin (min d e+1)) :
    ‖productTermL2 A B r‖ ≤
      (‖slotFactor (d-r.val) (e-r.val) r.val‖ *
        Real.sqrt (((d-r.val)+(e-r.val)).factorial : ℝ)) * (wordNorm A * wordNorm B) := by
  let a := transportArray (leftSize r) A
  let b := transportArray (rightSize r) B
  change ‖wickBlockL2 a b‖ ≤ _
  rw [wickBlockL2, norm_smul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_chaos_contract_le a b).trans ?_) (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have h := mul_le_mul_of_nonneg_right (opNorm_le_hsNorm (flatten a)) (hsNorm_nonneg (flatten b))
  simpa only [hsNorm_flatten, a, b, wordNorm_transport] using h

theorem norm_chaos_mul_le {d e : ℕ}
    {A : (Fin d → ι) → ℝ} {B : (Fin e → ι) → ℝ} (hA : Symmetric A) (hB : Symmetric B) :
    ‖∑ r, productTermL2 A B r‖ ≤ multiplicationConstant d e * (‖chaosL2 A‖ * ‖chaosL2 B‖) := by
  apply (norm_sum_le _ _).trans
  unfold multiplicationConstant
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro r _
  apply (norm_productTermL2_le A B r).trans
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (wordNorm_le_norm_chaosL2 hA) (wordNorm_le_norm_chaosL2 hB)
      (Real.sqrt_nonneg _) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))

theorem inner_chaosL2_ne {d e : ℕ} (h : d ≠ e) (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ) :
    ⟪chaosL2 A, chaosL2 B⟫ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  refine (integral_congr_ae ?_).trans (integral_chaos_mul_different_degrees h A B)
  filter_upwards [(memLp_chaos A).coeFn_toLp,(memLp_chaos B).coeFn_toLp] with x hA hB
  rw [chaosL2, chaosL2, hA, hB]
  exact mul_comm _ _

@[expose] noncomputable def gradedChaos {D : ℕ} (A : (i : Fin D) → (Fin i.val → ι) → ℝ) :
    (ι → ℝ) →₂[std ι] ℝ := ∑ i, chaosL2 (A i)

theorem norm_graded_term_le {D : ℕ}
    (A : (i : Fin D) → (Fin i.val → ι) → ℝ) (i : Fin D) :
    ‖chaosL2 (A i)‖ ≤ ‖gradedChaos A‖ := by
  have hnorm : ‖gradedChaos A‖ ^ 2 = ∑ j, ‖chaosL2 (A j)‖ ^ 2 := by
    unfold gradedChaos
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [inner_sum, Finset.sum_eq_single j, real_inner_self_eq_norm_sq]
    · intro k _ hk
      exact inner_chaosL2_ne (fun h => hk (Fin.ext h.symm)) _ _
    · simp
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (norm_nonneg _)
  rw [hnorm]
  exact Finset.single_le_sum (f := fun j => ‖chaosL2 (A j)‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

@[expose] noncomputable def gradedProduct {D E : ℕ}
    (A : (i : Fin D) → (Fin i.val → ι) → ℝ)
    (B : (j : Fin E) → (Fin j.val → ι) → ℝ) : (ι → ℝ) →₂[std ι] ℝ :=
  ∑ i, ∑ j, ∑ r, productTermL2 (A i) (B j) r

theorem gradedProduct_ae {D E : ℕ} {A : (i : Fin D) → (Fin i.val → ι) → ℝ}
    {B : (j : Fin E) → (Fin j.val → ι) → ℝ}
    (ha : ∀ i, Symmetric (A i)) (hb : ∀ j, Symmetric (B j)) :
    (gradedProduct A B : (ι → ℝ) → ℝ) =ᵐ[std ι]
      fun x => (∑ i, chaos (A i) x) * ∑ j, chaos (B j) x := by
  unfold gradedProduct
  refine (Lp.coeFn_finsetSum _ _).trans ((eventuallyEq_sum (fun i _ =>
    (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum (fun j _ => productL2_ae (ha i) (hb j))))).trans ?_)
  exact Filter.Eventually.of_forall (fun x => by
    simp only [Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm)

theorem norm_gradedProduct_le {D E : ℕ} {A : (i : Fin D) → (Fin i.val → ι) → ℝ}
    {B : (j : Fin E) → (Fin j.val → ι) → ℝ}
    (ha : ∀ i, Symmetric (A i)) (hb : ∀ j, Symmetric (B j)) :
    ‖gradedProduct A B‖ ≤ (∑ i : Fin D, ∑ j : Fin E, multiplicationConstant i.val j.val) *
      (‖gradedChaos A‖ * ‖gradedChaos B‖) := by
  unfold gradedProduct
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => (norm_sum_le _ _).trans ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun j _ => (norm_chaos_mul_le (ha i) (hb j)).trans ?_)
  apply mul_le_mul_of_nonneg_left
  · exact mul_le_mul (norm_graded_term_le A i) (norm_graded_term_le B j)
      (norm_nonneg _) (norm_nonneg _)
  · unfold multiplicationConstant
    exact Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))

#print axioms gradedProduct_ae
#print axioms norm_gradedProduct_le
#print axioms norm_chaos_mul_le
end Green17.SymmetricChaos
